;;; Observe the translated final lambda of the 64-bit address branch.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-export-canonical-result (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (names '(x86isa::ea-to-la$inline x86isa::canonical-address-p$inline))
         (rows (loop for name in names
                     collect (list (c3-schema-signature name world) (c3-schema-body name world))))
         (parent (second (first rows)))
         (application (third parent))
         (continuation (first application))
         (address (first (second continuation)))
         (boundary (expt 2 47))
         (cases (list (- -1 boundary) (- boundary) (1+ (- boundary))
                      -1 0 1 (- boundary 2) (1- boundary) boundary (1+ boundary)
                      (- (expt 2 63)) (1- (expt 2 63)) 1/2 -1/2 #c(1 2)
                      nil t :address '(1 . 2) "address")))
    (c3-logical-certificate source state)
    (c3-logical-certificate (namestring (merge-pathnames "segmentation.lisp" source)) state)
    (unless (and (eq (car continuation) 'lambda)
                 (equal (second continuation) '(x86isa::lin-addr)))
      (error "Unexpected 64-bit final lambda"))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list rows
             (loop for value in cases collect
                   (multiple-value-bind (errorp result)
                       (ev-w (third continuation) (list (cons address value)) world nil nil t nil nil)
                     (when errorp (error "Canonical-result observation failed: ~s" result))
                     (list value result))))
       out)
      (terpri out))))
