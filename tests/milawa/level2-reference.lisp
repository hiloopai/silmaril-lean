;; Load hash-verified source files supplied by check_level2.py. Compile just the
;; source recognizers and dispatcher in SBCL, with ACL2 world queries returning
;; the empty builder metadata used by these propositional definitions.
(defconstant image-extension "milawa-level2-fixture")
(defpackage "ACL2" (:use "CL"))
(defpackage "STR" (:use))
(defconstant acl2::hard :hard)

(defun acl2::er (kind function &rest detail)
  (error "Upstream generator error ~a in ~a: ~s" kind function detail))

(defun acl2::cw (&rest detail)
  (error "Upstream generator warning: ~s" detail))

(defun acl2::mksym (&rest parts)
  (intern (apply #'concatenate 'string (mapcar #'symbol-name parts)) *package*))

(defun acl2::table-alist (name world)
  (declare (ignore name world))
  nil)

(defun load-kernel (path)
  (let ((*package* (find-package "CL-USER")) (*read-eval* nil))
    (with-open-file (source path)
      (loop for form = (read source nil :eof)
            when (eq form :eof) do (error "Missing image-save event")
            until (equal form '(save-and-exit "base"))
            do (eval form)))))

(load-kernel (second sb-ext:*posix-argv*))
;; Preserve the standalone definitions where its package has a symbol of its
;; own. The remaining CL functions and macros provide the host for the generator.
(do-external-symbols (symbol "CL")
  (multiple-value-bind (existing status) (find-symbol (symbol-name symbol) "MILAWA")
    (when (and status (not (eq symbol existing)))
      (shadow (symbol-name symbol) "MILAWA"))))
(use-package "CL" "MILAWA")
(import 'acl2::hard "MILAWA")
(in-package "MILAWA")

(defun book-forms (path)
  (let ((*read-eval* nil))
    (with-open-file (stream path)
      (loop for form = (read stream nil :eof)
            until (eq form :eof) collect form))))

(defun find-definition (name forms)
  (loop for form in forms
        when (consp form)
          do (cond ((and (memberp (car form) '(defund defund@ definlined defun))
                         (eq (second form) name))
                    (return form))
                   ((eq (car form) 'encapsulate)
                    (let ((found (find-definition name (cddr form))))
                      (when found (return found)))))))

(defun install-function (form)
  (destructuring-bind (kind name formals &rest body) form
    (declare (ignore kind))
    (let ((code (remove-if (lambda (part) (and (consp part) (eq (car part) 'declare))) body)))
      (eval (dd.context-fn `(defun ,name ,formals ,@code))))))

(defun install-generator-functions (forms)
  (dolist (form forms)
    (when (consp form)
      (case (car form)
        (defun
         (when (and (symbolp (second form)) (eql 0 (search "DD." (symbol-name (second form)))))
           ;; This group defines dd.context-fn itself, so load ordinary bodies directly.
           (destructuring-bind (kind name formals &rest body) form
             (declare (ignore kind))
             (eval `(defun ,name ,formals
                      ,@(remove-if (lambda (part) (and (consp part) (eq (car part) 'declare)))
                                   body))))))
        (mutual-recursion (install-generator-functions (cdr form)))))))

(defun install-rule (definition)
  (destructuring-bind (tag name &key from derive where proof minatbl highlevel-override) definition
    (declare (ignore tag))
    (let* ((events (dd.defderiv-fn name from derive where proof minatbl highlevel-override nil))
           (recognizer-name (acl2::mksym name '-okp))
           (recognizer (find-definition recognizer-name (list events))))
      (unless recognizer (error "Missing recognizer for ~a" name))
      (install-function recognizer))))

(defun formula-instance (pattern change missing)
  (cond ((symbolp pattern)
         (if (eq pattern change)
             (logic.pequal (list missing 'x) pattern)
             (logic.pequal pattern pattern)))
        ((eq (car pattern) 'v)
         (logic.por (formula-instance (second pattern) change missing)
                    (formula-instance (third pattern) change missing)))
        ((eq (car pattern) '!)
         (logic.pnot (formula-instance (second pattern) change missing)))
        (t (error "Unsupported fixture pattern: ~a" pattern))))

(defun instantiate-rule (definition &optional change)
  (destructuring-bind (tag name &key from derive proof) definition
    (declare (ignore tag proof))
    (let* ((conclusion (formula-instance derive change 'absent))
           (premises (loop for (kind var pattern) in from
                           when (eq kind 'proof)
                             collect (list 'theorem (formula-instance pattern change 'absent)))))
      (list name conclusion premises))))

(defun emit-case (stream name variant appeal arities thms expected-head expected-tree)
  (let* ((well-formed (logic.appealp appeal))
         (head (and well-formed (level2.step-okp appeal nil thms arities)))
         (tree (and well-formed (level2.proofp appeal nil thms arities)))
         (id (intern (format nil "~a-~a" name variant))))
    (unless (and (eq (not (not head)) expected-head) (eq (not (not tree)) expected-tree))
      (error "Unexpected upstream verdict for ~a: head ~a tree ~a" id head tree))
    (format stream "  ~s~%" (list id expected-head expected-tree arities thms appeal))))

(defun emit-rule-cases (stream definition)
  (destructuring-bind (name conclusion premises) (instantiate-rule definition)
    (let* ((appeal (list name conclusion premises))
           (thms (mapcar #'logic.conclusion premises))
           (extra-child (list 'theorem (logic.pequal 'bad 'bad))))
      (emit-case stream name 'positive appeal nil thms t t)
      (emit-case stream name 'nil-extras (append appeal '(nil)) nil thms t t)
      (emit-case stream name 'conclusion (list name (logic.pequal 'bad 'bad) premises)
                 nil thms nil nil)
      (emit-case stream name 'extra-child (list name conclusion (cons extra-child premises))
                 nil thms nil nil)
      (emit-case stream name 'missing-child (list name conclusion (cdr premises))
                 nil thms nil nil)
      (emit-case stream name 'child-conclusion (list name conclusion (cons extra-child (cdr premises)))
                 nil thms nil nil)
      (emit-case stream name 'extras (append appeal '(extra)) nil thms nil nil)
      (emit-case stream name 'unchecked-child appeal nil (cdr thms) t nil)
      (when (cdr premises)
        (emit-case stream name 'order (list name conclusion (reverse premises)) nil thms nil nil))
      (dolist (binding (getf (cddr definition) :from))
        (when (eq (first binding) 'formula)
          (let ((bad (instantiate-rule definition (third binding))))
            (emit-case stream name 'unbound-arity bad nil thms nil nil)
            (emit-case stream name 'bound-arity bad '((absent . 1)) thms t t)
            (emit-case stream name 'wrong-arity bad '((absent . 2)) thms nil nil)))))))

(defun emit-cross-rule-cases (stream)
  (let* ((a (logic.pequal 'x 'x))
         (b (logic.pequal 'y 'y))
         (c (logic.pequal 'z 'z))
         (leaf (list 'theorem (logic.por a b)))
         (commute (list 'build.commute-or (logic.por b a) (list leaf)))
         (expand (list 'build.right-expansion (logic.por (logic.por b a) c) (list commute)))
         (fallback (list 'expansion (logic.por c (logic.conclusion expand)) (list expand)))
         (bad (logic.pequal '(absent x) 'x))
         (evaluation '(base-eval (pequal* (natp (quote 0)) (quote t)))))
    (emit-case stream 'mixed 'nested fallback nil (list (logic.conclusion leaf)) t t)
    (emit-case stream 'fallback 'theorem leaf nil (list (logic.conclusion leaf)) t t)
    (emit-case stream 'fallback 'missing-theorem leaf nil nil nil nil)
    (emit-case stream 'fallback 'base-eval evaluation '((natp . 1)) nil t t)
    (emit-case stream 'fallback 'bad-base-arity evaluation '((natp . 2)) nil nil nil)
    (emit-case stream 'fallback 'unknown (list 'unknown a) nil nil nil nil)
    (emit-case stream 'fallback 'builder-only (list 'build.lhs-cancel-neg-neg a) nil nil nil nil)
    (emit-case stream 'fallback 'improper-subproofs
               (list 'build.commute-or (logic.por b a) (cons leaf 'bad)) nil
               (list (logic.conclusion leaf)) nil nil)
    ;; Arity checks on proof arguments belong to recursive proof checking.
    (emit-case stream 'commute-or 'bad-premise-arity
               (list 'build.commute-or (logic.por a bad)
                     (list (list 'theorem (logic.por bad a))))
               nil (list (logic.por bad a)) t nil)))

(destructuring-bind (kernel context generator level2 build rewrite clauses output)
    (cdr sb-ext:*posix-argv*)
  (declare (ignore kernel))
  (handler-bind ((style-warning #'muffle-warning))
    (install-generator-functions (book-forms context))
    ;; Later definitions in this file emit LaTeX and depend on ACL2 I/O.
    (install-generator-functions
     (loop for form in (book-forms generator)
           when (and (consp form) (eq (car form) 'defun)
                     (not (eq (second form) 'dd.open-output-channel)))
             collect form
           until (and (consp form) (eq (second form) 'dd.defderiv-fn))))
    (let* ((level-forms (book-forms level2))
           (step (find-definition 'level2.step-okp level-forms))
           (entries (cdr (third (fifth step))))
           (methods (loop for (test action) in entries
                          unless (eq test t)
                            collect (progn
                                      (unless (eq (first test) 'equal)
                                        (error "Unexpected dispatcher entry: ~a" action))
                                      (second (third test)))))
           (definitions (append (book-forms build) (book-forms rewrite) (book-forms clauses)))
           (rules (loop for name in methods
                        collect (or (find-if (lambda (form) (and (consp form)
                                                                (eq (car form) 'defderiv)
                                                                (eq (second form) name)))
                                             definitions)
                                    (error "Missing source rule: ~a" name)))))
      (unless (= (length (remove-duplicates methods)) 26) (error "Unexpected dispatcher size"))
      (dolist (rule rules) (install-rule rule))
      (dolist (name '(level2.step-okp level2.flag-proofp level2.proofp))
        (install-function (or (find-definition name level-forms)
                              (error "Missing dispatcher function: ~a" name))))
      (with-open-file (stream output :direction :output :if-exists :supersede)
        (format stream "(~s (~%" methods)
        (dolist (rule rules) (emit-rule-cases stream rule))
        (emit-cross-rule-cases stream)
        (format stream "))~%")))))
