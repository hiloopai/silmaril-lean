;;; Export the translated fault-record predicates and exercise them on ACL2 objects.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-export-fault-classification (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (page 'x86isa::page-fault-p)
         (interrupt 'x86isa::general-interrupt-p)
         (names (list page interrupt 'true-listp 'len 'unsigned-byte-p
                      'signed-byte-p 'integer-range-p))
         (width (cadr (c3-property 'x86isa::*max-linear-address-size* 'const world)))
         (bound (expt 2 (1- width)))
         (error-bound (expt 2 64))
         (cases (list nil :bad '(:page-fault) '(:interrupt)
                      '(:page-fault 0 0 0) '(:interrupt 0 0)
                      '(:page-fault 0 0 . :tail) '(:interrupt 0 . :tail)
                      (list :page-fault 0 (- bound))
                      (list :page-fault (1- error-bound) (1- bound))
                      (list :page-fault 0 (1- (- bound)))
                      (list :page-fault 0 bound)
                      (list :page-fault error-bound 0)
                      '(:page-fault -1 0) '(:page-fault 1/2 0)
                      '(:page-fault 0 1/2) '(x86isa::page-fault 0 0)
                      '(:interrupt 0) '(:interrupt 255) '(:interrupt 256)
                      '(:interrupt -1) '(:interrupt 1/2) '(:interrupt nil)
                      '(x86isa::interrupt 0))))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (loop for name in names
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             width
             (loop for object in cases
                   collect (list object
                                 (c3-schema-logical-call page (list object) world)
                                 (c3-schema-logical-call interrupt (list object) world))))
       out)
      (terpri out))))
