;; The Python runner verifies the standalone kernel and all four event indexes.
;; Compile their DEFINE bodies to query the actual guards. The fixtures only
;; use authored contexts; this program does not replay proof admissions.
(defconstant image-extension "milawa-level3-fixture")

(defun load-kernel (path)
  (let ((*package* (find-package "CL-USER")) (*read-eval* nil))
    (with-open-file (source path)
      (loop for form = (read source nil :eof)
            when (eq form :eof) do (error "Missing image-save event")
            until (equal form '(save-and-exit "base"))
            do (eval form)))))

(load-kernel (second sb-ext:*posix-argv*))
(cl:in-package "MILAWA")

(cl:defun install-definitions (files)
  (cl:let ((cl:*read-eval* nil))
    (cl:dolist (path files)
      (cl:with-open-file (source path)
        (cl:loop for form = (cl:read source nil :eof)
                 until (cl:eq form :eof)
                 when (cl:eq (cl:car form) 'define)
                 do (cl:destructuring-bind (_ name formals body measure inline proof) form
                      (cl:declare (cl:ignore _ measure proof))
                      (cl:handler-bind ((cl:style-warning #'cl:muffle-warning))
                        (cl-user::defun-safe-fn name formals body inline))))))))

(cl:defun raw-body (name)
  (cl:third (cl:assoc name cl-user::*defined-functions-table*)))

(cl:defun print-line (stream data)
  (cl:format stream "~s~%" data))

(cl:defun emit (stream id proof atbl axioms thms guard accepted cl:&optional unsupported)
  (cl:let* ((appeal (logic.appealp proof))
            (head (and appeal (level3.step-okp proof axioms thms atbl)))
            (tree (and appeal (level3.proofp proof axioms thms atbl))))
    (cl:unless (and (cl:eq (not (not head)) guard) (cl:eq (not (not tree)) accepted))
      (cl:error "Unexpected source verdict for ~a: guard ~s, checker ~s" id head tree))
    (print-line stream (list id guard accepted unsupported atbl axioms thms))
    (print-line stream proof)))

(cl:defun signed (negative x y)
  (cl:let ((formula (logic.pequal x y)))
    (if negative (logic.pnot formula) formula)))

(cl:defun disjoin (prefix formula)
  (if prefix (logic.por prefix formula) formula))

(cl:defun cases (stream gates-axioms gates-thms)
  (cl:let ((atbl '((not . 1) (equal . 2) (iff . 2) (if . 3) (f . 1)))
           (prefix (logic.pequal 'p 'q)))
    (cl:flet ((reflex (id formula subproofs extras arities axioms thms guard accept)
                (emit stream id (list 'build.reflexivity formula subproofs extras)
                      arities axioms thms guard accept)))
      (reflex 'variable '(pequal* x x) nil nil atbl gates-axioms gates-thms t t)
      (emit stream 'bare-reflexivity '(build.reflexivity (pequal* x x))
            atbl gates-axioms gates-thms t t)
      (reflex 'function '(pequal* (f x) (f x)) nil nil atbl gates-axioms gates-thms t t)
      (reflex 'wrong-arity '(pequal* (f x y) (f x y)) nil nil atbl gates-axioms gates-thms nil nil)
      (reflex 'missing-arity '(pequal* (missing x) (missing x)) nil nil atbl
              gates-axioms gates-thms nil nil)
      (reflex 'unequal '(pequal* x y) nil nil atbl gates-axioms gates-thms nil nil)
      (reflex 'extra '(pequal* x x) nil 'extra atbl gates-axioms gates-thms nil nil)
      (reflex 'child '(pequal* x x) '((axiom (pequal* x x))) nil atbl gates-axioms gates-thms nil nil)
      (cl:dolist (axiom gates-axioms)
        (reflex 'missing-axiom-gate '(pequal* x x) nil nil atbl
                (cl:remove axiom gates-axioms :test #'equal) gates-thms t nil))
      (cl:dolist (theorem gates-thms)
        (reflex 'missing-theorem-gate '(pequal* x x) nil nil atbl
                gates-axioms (cl:remove theorem gates-thms :test #'equal) t nil))
      (cl:dolist (name '(not equal iff if))
        (reflex 'bad-wrapper-arity '(pequal* x x) nil nil
                (cl:acons name 7 (cl:remove name atbl :key #'cl:car))
                gates-axioms gates-thms t nil)))
    (cl:dolist (method '(build.commute-pequal build.disjoined-commute-pequal
                         build.commute-not-pequal build.disjoined-commute-not-pequal))
      (cl:let* ((negative (cl:member method '(build.commute-not-pequal build.disjoined-commute-not-pequal)))
                (joined (cl:member method '(build.disjoined-commute-pequal build.disjoined-commute-not-pequal)))
                (disjunct (and joined prefix))
                (in (disjoin disjunct (signed negative 'a 'b)))
                (out (disjoin disjunct (signed negative 'b 'a)))
                (self (disjoin disjunct (signed negative 'a 'a)))
                (child (list 'theorem in))
                (thms (cons in gates-thms)))
        (emit stream method (list method out (list child)) atbl gates-axioms thms t t)
        (emit stream 'wrong-conclusion (list method in (list child)) atbl gates-axioms thms nil nil)
        (emit stream 'missing-child (list method out nil) atbl gates-axioms thms nil nil)
        (emit stream 'extra-child (list method out (list child child)) atbl gates-axioms thms nil nil)
        (emit stream 'extras (list method out (list child) 'extra) atbl gates-axioms thms nil nil)
        (emit stream 'unproved-child (list method out (list child)) atbl gates-axioms gates-thms t nil)
        (emit stream 'same-terms (list method self (list (list 'theorem self))) atbl
              gates-axioms (cons self gates-thms) t t)
        (cl:when joined
          (emit stream 'wrong-disjunct (list method (logic.por (logic.pequal 'q 'p)
                                                             (logic.vrhs out))
                                             (list child)) atbl gates-axioms thms nil nil))))
    (emit stream 'mixed-level2-level3
          '(build.commute-or (por* (pequal* x x) (pequal* y y))
             ((expansion (por* (pequal* y y) (pequal* x x))
                ((build.reflexivity (pequal* x x))))))
          atbl gates-axioms gates-thms t t)
    (emit stream 'fallback-negative '(theorem (pequal* x x)) atbl gates-axioms gates-thms nil nil)
    (emit stream 'internal-recipe
          '(build.disjoined-transitivity-of-pequal-lemma-1 (pequal* x x))
          atbl gates-axioms gates-thms nil nil t)
    (emit stream 'unknown '(build.unknown (pequal* x x)) atbl gates-axioms gates-thms nil nil t)))

(cl:defun schema-cases (stream path axioms thms)
  (cl:let ((atbl '((not . 1) (equal . 2) (iff . 2) (if . 3) (fixture-f . 1))))
    (cl:with-open-file (input path)
      (cl:loop for record = (cl:read input nil nil) while record
               do (cl:destructuring-bind (name result premises altered term-argument) record
                    (cl:let* ((inputs (cl:mapcar (cl:lambda (f) (list 'theorem f)) premises))
                              (known (cl:append premises thms))
                              (proof (list name result inputs)))
                      (emit stream name proof atbl axioms known t t)
                      (emit stream 'schema-conclusion (list name (logic.pnot result) inputs)
                            atbl axioms known nil nil)
                      (cl:when altered
                        (cl:let* ((new-premises (cdr altered))
                                  (altered-inputs (cl:mapcar (cl:lambda (f) (list 'theorem f))
                                                            new-premises)))
                          (emit stream 'schema-repeated-metavariable
                                (list name (car altered) altered-inputs) atbl axioms
                                (cl:append new-premises thms) nil nil)))
                      (emit stream 'schema-extras (cl:append proof '(extra)) atbl axioms known nil nil)
                      (emit stream 'schema-extra-child (list name result (cons '(axiom (pequal* x x)) inputs))
                            atbl axioms known nil nil)
                      (cl:when inputs
                        (emit stream 'schema-unproved-child proof atbl axioms
                              (cl:remove (car premises) known :test #'equal) t nil))
                      (cl:when (cdr inputs)
                        (emit stream 'schema-reversed-inputs (list name result (cl:reverse inputs))
                              atbl axioms known nil nil))
                      (cl:when (and term-argument (not (equal name 'build.not-pequal-constants)))
                        (emit stream 'schema-missing-arity proof
                              (cl:remove 'fixture-f atbl :key #'car) axioms known nil nil))))))))

(cl:defun variadic-cases (stream axioms thms)
  (cl:let* ((atbl '((not . 1) (equal . 2) (iff . 2) (if . 3)))
            (p '(pequal* p p)) (a '(pequal* a a)) (b '(pequal* b b))
            (c '(pequal* c c))
            (base (logic.por (logic.pnot a) (logic.por (logic.pnot b) c)))
            (ap (list 'theorem a)) (bp (list 'theorem b))
            (basep (list 'theorem base))
            (d (logic.por a b)) (goal (logic.por b (logic.por c a)))
            (known (cl:append (list a b c base d (logic.por a c)
                                    (logic.por p a) (logic.por p b) (logic.por p base)) thms))
            (mp (list 'build.modus-ponens-list c (list basep ap bp)))
            (subset (list 'build.generic-subset goal
                          (list (list 'theorem d)) (list (list a b) (list b c a))))
            (assoc (list 'build.multi-assoc-expansion (logic.por goal c)
                         (list (list 'theorem (logic.por a c))) (list b c a))))
    (emit stream 'modus-ponens-list mp atbl axioms known t t)
    (emit stream 'modus-ponens-list-order (list 'build.modus-ponens-list c (list basep bp ap))
          atbl axioms known nil nil)
    (emit stream 'modus-ponens-list-zero (list 'build.modus-ponens-list c (list (list 'theorem c)))
          atbl axioms known t t)
    (cl:let ((proofs (cl:mapcar (cl:lambda (f) (list 'theorem (logic.por p f))) (list base a b))))
      (emit stream 'disjoined-modus-ponens-list
            (list 'build.disjoined-modus-ponens-list (logic.por p c) proofs) atbl axioms known t t)
      (emit stream 'disjoined-modus-ponens-list-left
            (list 'build.disjoined-modus-ponens-list (logic.por a c) proofs) atbl axioms known nil nil))
    (emit stream 'generic-subset subset atbl axioms known t t)
    (emit stream 'generic-subset-bad-extras
          (cl:append (cl:subseq subset 0 3) (list (list (list a b) (list c a))))
          atbl axioms known nil nil)
    (emit stream 'generic-subset-dotted-inner
          (cl:append (cl:subseq subset 0 3)
                     (list (list (list* a b 'terminal) (list* b c a 'terminal))))
          atbl axioms known t t)
    (emit stream 'multi-assoc-expansion assoc atbl axioms known t t)
    (emit stream 'multi-assoc-expansion-absent
          (cl:append (cl:subseq assoc 0 3) (list (list b c))) atbl axioms known nil nil)))

(cl:let ((args (cl:cddr sb-ext:*posix-argv*))
         (cl:*print-pretty* nil) (cl:*print-circle* nil))
  (install-definitions (cl:butlast args 2))
  (cl:with-open-file (stream (cl:car (cl:last args)) :direction :output :if-exists :supersede)
    (cl:let* ((step (raw-body 'level3.step-okp))
              (branches (cl:cdaddr step))
              (wrapper (raw-body 'level3.proofp))
              (sources (cl:cdadr wrapper))
              (axioms (cl:loop for gate in sources when (cl:eq (cl:third gate) 'axioms)
                               collect (list (cl:caadr gate) (cl:eval (cl:second gate)))))
              (thms (cl:loop for gate in sources when (cl:eq (cl:third gate) 'thms)
                             collect (list (cl:caadr gate) (cl:eval (cl:second gate))))))
      (print-line stream (cl:loop for (test call) in (cl:butlast branches)
                                 collect (list (cl:second (cl:third test)) call)))
      (print-line stream (cl:car (cl:last branches)))
      (print-line stream axioms)
      (print-line stream thms)
      (cl:let ((as (cl:mapcar #'cl:second axioms)) (ts (cl:mapcar #'cl:second thms)))
        (cases stream as ts)
        (schema-cases stream (cl:car (cl:last args 2)) as ts)
        (variadic-cases stream as ts)))))
