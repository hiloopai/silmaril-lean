;;; Inspect certified logical bodies and evaluate only small persistent objects.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-boolean-reader-field (read-name write-name key exports tuples world)
  (let ((reader (assoc read-name tuples))
        (writer (assoc write-name tuples)))
    (dolist (method (list reader writer))
      (unless (and method (equal (c3-schema-export-tuple method) (assoc (car method) exports)))
        (error "Inconsistent certified export tuple for ~s" method)))
    (list key reader writer
          (loop for name in (append (subseq reader 0 2) (subseq writer 0 2))
                collect (list (c3-schema-signature name world)
                              (c3-schema-body name world) (guard name t world)))
          (c3-schema-fix-branch world key))))

(defun c3-boolean-reader-samples (world)
  (flet ((update (name value state)
           (c3-schema-logical-call name (list value state) world)))
    (let* ((enable-false (update 'x86isa::!enable-peripherals$a nil nil))
           (handle-false (update 'x86isa::!handle-exceptions$a nil nil))
           (both (update 'x86isa::!handle-exceptions$a nil enable-false))
           (bad-value (list (list (cons '(:enable-peripherals) 7) '((:handle-exceptions))))))
      (loop for (label object) in
            (list (list :empty nil)
                  (list :enable-false enable-false)
                  (list :handle-false handle-false)
                  (list :both-false both)
                  (list :bad-value bad-value)
                  (list :bad-order (list (reverse (car both))))
                  (list :bad-tail (cons (car both) :bad))
                  (list :atom 0)
                  (list :enable-fixed (update 'x86isa::!enable-peripherals$a 0 both))
                  (list :handle-fixed (update 'x86isa::!handle-exceptions$a 0 both)))
            collect (list label object
                          (c3-schema-logical-call 'x86isa::enable-peripherals$a (list object) world)
                          (c3-schema-logical-call 'x86isa::handle-exceptions$a (list object) world))))))

(defun c3-export-boolean-readers (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (book (namestring (merge-pathnames "state.lisp" source)))
         (cache (c3-logical-certificate book state))
         (event (c3-schema-event cache 'defabsstobj-events 'x86isa::x86))
         (exports (getf (cddr event) :exports))
         (tuples (car (absstobj-tuples-lst 'x86isa::x86 world))))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (list (c3-boolean-reader-field 'x86isa::enable-peripherals 'x86isa::!enable-peripherals
                                           :enable-peripherals exports tuples world)
                   (c3-boolean-reader-field 'x86isa::handle-exceptions 'x86isa::!handle-exceptions
                                           :handle-exceptions exports tuples world))
             (c3-boolean-reader-samples world))
       out)
      (terpri out))))
