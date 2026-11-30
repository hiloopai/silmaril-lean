;;; Inspect certified event metadata and logical declarations. No stobj is constructed or evaluated.
(in-package "ACL2")

(defun c3-schema-event (node op name)
  (when (consp node)
    (if (and (eq (car node) op) (consp (cdr node)) (eq (cadr node) name))
        node
      (or (c3-schema-event (car node) op name)
          (c3-schema-event (cdr node) op name)))))

(defun c3-schema-body (name world)
  (remove-guard-holders (c3-property name 'unnormalized-body world) world))

(defun c3-schema-signature (name world)
  (unless (and (function-symbolp name world) (logicp name world)
               (eql (arity name world) (length (formals name world))))
    (error "Missing logical signature for ~s" name))
  (list name (arity name world) (formals name world) (stobjs-in name world)
        (stobjs-out name world) (symbol-class name world)
        (getpropc name 'stobj-function nil world)))

(defun c3-schema-export-tuple (tuple)
  (destructuring-bind (public logic exec) tuple
    (list public :logic logic :exec exec)))

(defun c3-schema-method (tuple key operation arrayp world)
  (destructuring-bind (public logic foundation) tuple
    (let* ((formals (formals logic world))
           (state (car (last formals)))
           (index (if arrayp (car formals) ''nil))
           (value (if (eq operation 'x86isa::xw) (car (last formals 2)) nil))
           (expected (append (list operation (list 'quote key) index)
                             (and value (list value)) (list state))))
      (unless (equal (c3-schema-body public world) (cons logic (formals public world)))
        (error "Unexpected abstract wrapper for ~s" public))
      (unless (equal (c3-schema-body logic world) expected)
        (error "Unexpected logical projection for ~s" logic))
      (mapcar (lambda (name) (c3-schema-signature name world))
              (list public logic foundation)))))

(defun c3-schema-field (decl key foundation-decl template read write world)
  (let* ((props (cdr decl))
         (type (cadr (assoc-keyword :type props)))
         (arrayp (and (consp type) (eq (car type) 'array)))
         (meta (list (access defstobj-field-template template :fieldp-name)
                     (access defstobj-field-template template :accessor-name)
                     (access defstobj-field-template template :updater-name)
                     (access defstobj-field-template template :length-name)
                     (access defstobj-field-template template :resize-name)))
         (children (loop for property in '(:child-accessor :child-updater)
                         for name = (cadr (assoc-keyword property props))
                         when name collect (c3-schema-signature name world))))
    (list decl key foundation-decl
          (mapcar (lambda (name)
                    (and name (function-symbolp name world)
                         (c3-schema-signature name world)))
                  meta)
          (c3-schema-method read key 'x86isa::xr arrayp world)
          (c3-schema-method write key 'x86isa::xw arrayp world)
          children)))

(defun c3-export-logical-schema (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (st 'x86isa::x86)
         (foundation 'x86isa::x86$c)
         (state-book (namestring (merge-pathnames "state.lisp" source)))
         (cache (c3-logical-certificate state-book state))
         (abstract (c3-schema-event cache 'defabsstobj-events st))
         (concrete (c3-schema-event cache 'defstobj foundation))
         (live (get-event st world))
         (options (cddr abstract))
         (tuples (car (absstobj-tuples-lst st world)))
         (fields (remove :doc (cadr (c3-property 'x86isa::*x86isa-state* 'const world)) :key #'car))
         (keys (cadr (c3-property 'x86isa::*x86-field-names-as-keywords* 'const world)))
         (foundation-fields (loop for field in (cddr concrete) while (consp field) collect field))
         (templates (access defstobj-template (defstobj-template foundation (cddr concrete) world)
                            :field-templates))
         (picked '(x86isa::app-view$c x86isa::update-app-view$c x86isa::app-view$cp
                   booleanp eq)))
    (c3-logical-certificate source state)
    (unless (and (eq (car live) 'defabsstobj) (eq (getf options :foundation) foundation)
                 (equal concrete (get-event foundation world))
                 (equal (getf options :corr-fn) (getf (cddr live) :corr-fn))
                 (= (length fields) (length keys) (length foundation-fields) (length templates))
                 (= (length (cddr tuples)) (* 2 (length fields)))
                 (equal (c3-schema-export-tuple (first tuples)) (getf options :recognizer))
                 (equal (c3-schema-export-tuple (second tuples)) (getf options :creator))
                 (equal (mapcar #'c3-schema-export-tuple (cddr tuples))
                        (getf options :exports)))
      (error "Inconsistent cached and live X86 schema metadata"))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (list (car live) st (car abstract) (car concrete) foundation
                   (getf options :corr-fn) (nthcdr (+ 2 (length foundation-fields)) concrete)
                   (mapcar (lambda (tuple) (mapcar (lambda (name) (c3-schema-signature name world)) tuple))
                           (subseq tuples 0 2))
                   (c3-schema-body (second (second tuples)) world)
                   (mapcar (lambda (name) (c3-schema-signature name world))
                           '(x86isa::xr x86isa::xw)))
             (loop for decl in fields for key in keys for concrete-decl in foundation-fields
                   for template in templates
                   for rest on (cddr tuples) by #'cddr
                   collect (c3-schema-field decl key concrete-decl template
                                            (car rest) (cadr rest) world))
             (loop for fn in picked
                   collect (list (c3-schema-signature fn world) (c3-schema-body fn world))))
       out)
      (terpri out))))

(defun c3-app-view-guard-obligation (name exec guard-pre st foundation corr world)
  (let ((obligation (make-implication
                     (cons (list corr foundation st) (flatten-ands-in-lit! guard-pre))
                     (conjoin (flatten-ands-in-lit! (guard exec t world))))))
    (unless (tautologyp obligation world)
      (list (absstobj-name name :guard-thm) obligation))))

(defun c3-app-view-obligations (reader writer creator st foundation corr recog world)
  (destructuring-bind (read-name read-logic read-exec) reader
    (destructuring-bind (write-name write-logic write-exec) writer
      (destructuring-bind (create-name create-logic create-exec) creator
        (let* ((read-formals (list st))
               (write-formals (list (first (formals write-logic world)) st))
               (write-guard (subst st (second (formals write-logic world))
                                   (guard write-logic t world))))
          (list
           (list (absstobj-name create-name :correspondence)
                 (absstobj-correspondence-formula create-logic create-exec corr nil *t* st foundation world))
           (list (absstobj-name create-name :preserved)
                 (absstobj-preserved-formula create-logic create-exec nil *t* st foundation recog world))
           (list (absstobj-name read-name :correspondence)
                 (absstobj-correspondence-formula read-logic read-exec corr read-formals
                                                  (guard read-logic t world) st foundation world))
           (list (absstobj-name write-name :correspondence)
                 (absstobj-correspondence-formula write-logic write-exec corr write-formals
                                                  write-guard st foundation world))
           (list (absstobj-name write-name :preserved)
                 (absstobj-preserved-formula write-logic write-exec write-formals write-guard
                                             st foundation recog world))
           (c3-app-view-guard-obligation read-name read-exec *t* st foundation corr world)
           (c3-app-view-guard-obligation write-name write-exec write-guard st foundation corr world)))))))

(defun c3-app-view-projection (cache st foundation corr world)
  ;; X86-CORR is local to the generator's encapsulate. Expand the pinned generator
  ;; on the live state spec and match both public events against the certificate.
  (let* ((fields (remove :doc (cadr (c3-property 'x86isa::*x86isa-state* 'const world)) :key #'car))
         (expansion
           (rstobj2::defrstobj-fn
            (list* st (append fields
                              '(:inline t :non-memoizable t
                                :enable '(bigmem::read-mem-over-write-mem
                                          bigmem::read-mem-from-nil
                                          bigmem::loghead-identity-alt)
                                :accessor x86isa::xr :updater x86isa::xw
                                :accessor-template (x) :updater-template (! x))))))
         (definition (c3-schema-event expansion 'defun-nx corr))
         (clauses (cdr (fourth definition)))
         (clause (nth (position 'x86isa::app-view fields :key #'car) clauses)))
    (unless (and (equal (c3-schema-event expansion 'defstobj foundation)
                        (c3-schema-event cache 'defstobj foundation))
                 (equal (c3-schema-event expansion 'defabsstobj-events st)
                        (c3-schema-event cache 'defabsstobj-events st))
                 (eq (car (fourth definition)) 'and)
                 (= (length clauses) (length fields)))
      (error "Generated X86 correspondence does not match the certified interface"))
    (list (second definition) (third definition) clause)))

(defun c3-schema-logical-call (name arguments world)
  (multiple-value-bind (errorp result)
      (ev-fncall-w name arguments world nil nil t nil nil)
    (when errorp (error "Logical fixture call failed for ~s: ~s" name result))
    result))

(defun c3-app-view-samples (world)
  (let ((false-entry (cons '(:app-view) nil)))
    (loop for (label state) in
          (list (list :empty nil)
                (list :stored-false (list (list false-entry)))
                (list :other-field '((((:fault) . 4))))
                (list :later-key (list (list false-entry (cons '(:ms) 3))))
                (list :bad-value '((((:app-view) . 2))))
                (list :atom :bad)
                (list :bad-tail (cons (list false-entry) :bad)))
          collect (list label state
                        (c3-schema-logical-call 'x86isa::x86$ap (list state) world)
                        (c3-schema-logical-call 'x86isa::app-view$a (list state) world)))))

(defun c3-app-view-fix-samples (world)
  (let ((stored-false '((((:app-view))))))
    (loop for value in '(nil t 0)
          for updated = (c3-schema-logical-call 'x86isa::!app-view$a (list value stored-false) world)
          collect (list value
                        (c3-schema-logical-call 'acl2::bool-fix$inline (list value) world)
                        (c3-schema-logical-call 'x86isa::app-view$a (list updated) world)
                        updated))))

(defun c3-schema-fix-branch (world field)
  (let* ((name 'x86isa::x86-elem-fix)
         (body (c3-schema-body name world))
         (key (first (formals name world))))
    (loop while (and (consp body) (eq (car body) 'if))
          for test = (second body)
          do (unless (and (eq (car test) 'eql) (eq (second test) key))
               (error "Unexpected element fix dispatch"))
             (when (equal (third test) (list 'quote field))
               (return-from c3-schema-fix-branch (list (c3-schema-signature name world) test (third body))))
             (setf body (fourth body)))
    (error "No element fix branch for ~s" field)))

(defun c3-export-app-view (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (st 'x86isa::x86)
         (foundation 'x86isa::x86$c)
         (book (namestring (merge-pathnames "state.lisp" source)))
         (cache (c3-logical-certificate book state))
         (event (c3-schema-event cache 'defabsstobj-events st))
         (corr (getf (cddr event) :corr-fn))
         (tuples (car (absstobj-tuples-lst st world)))
         (reader (assoc 'x86isa::app-view tuples))
         (writer (assoc 'x86isa::!app-view tuples))
         (recognizer (first tuples))
         (creator (second tuples))
         (selected '(x86isa::app-view x86isa::app-view$a x86isa::!app-view x86isa::!app-view$a
                     x86isa::x86p x86isa::create-x86$a
                     x86isa::xw x86isa::x86rec-set x86isa::x86rec-set1
                     x86isa::x86-elem-fix-top bool-fix$inline))
         (theorems '(x86isa::elem-p-of-xr-app-view x86isa::xr-of-nil x86isa::x86p-xw
                     x86isa::xr-of-xw-intra-field)))
    (c3-logical-certificate source state)
    (dolist (tuple (list reader writer))
      (unless (equal (c3-schema-export-tuple tuple) (assoc (car tuple) (getf (cddr event) :exports)))
        (error "APP-VIEW export tuple differs from its certified event: ~s" tuple)))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (list st foundation corr reader writer recognizer creator)
             (c3-app-view-projection cache st foundation corr world)
             (mapcar (lambda (name)
                       (list (c3-schema-signature name world) (c3-schema-body name world)
                             (guard name t world)))
                     selected)
             (c3-schema-fix-branch world :app-view)
             (c3-app-view-obligations reader writer creator st foundation corr (second recognizer) world)
             (mapcar (lambda (name) (list name (c3-property name 'theorem world))) theorems)
             (c3-app-view-samples world)
             (c3-app-view-fix-samples world))
       out)
      (terpri out))))
