;;; Observe the translated RME08 permission gate with a supplied continuation.
(in-package "ACL2")

(load (merge-pathnames "peripheral-physical-write.lisp" *load-truename*))

(defun c3-rme08-attributes (attributes &optional tail)
  (cons (list (c3-peripheral-entry :seg-hidden-attr 1 attributes)) tail))

(defun c3-rme08-permission-eval (body formals args world)
  (let ((term (c3-peripheral-logical-term body world
                '((x86isa::seg-hidden-attri . x86isa::seg-hidden-attri$a)) nil)))
    (multiple-value-bind (errorp value)
        (ev-w term (pairlis$ formals args) world nil nil t nil nil)
      (when errorp (error "Logical RME08 permission observation failed: ~s" value))
      value)))

(defun c3-export-rme08-read-permission (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (names '(x86isa::rme08$inline
                  x86isa::code-segment-descriptor-attributesbits->r$inline
                  x86isa::code-segment-descriptor-attributesbits-fix /=))
         (rows (loop for name in names collect
                     (list (c3-schema-signature name world) (c3-schema-body name world))))
         (body (second (first rows)))
         (test (second body))
         (supplied 'c3-read-continuation)
         (projection (list 'if test (third body) supplied))
         (formals (append (formals 'x86isa::rme08$inline world) (list supplied)))
         (blocked (c3-rme08-attributes 1))
         (readable (c3-rme08-attributes 2))
         (cases (list (list 1 17 1 :r blocked :continue)
                      (list 1 -17 1 :r readable :continue)
                      (list 0 17 1 :r blocked :continue)
                      (list 1 17 2 :r blocked :continue)
                      (list 1 17 1 :x blocked :continue)
                      (list 1 17 1 'r blocked :continue)
                      (list 1 17 3/2 :r blocked :continue)
                      (list :mode :address 1 :r blocked :continue)
                      (list 3/2 1/2 1 :r blocked nil)
                      (list -1 0 1 :r nil '(value . :tail))
                      (list 1 :address 1 :r :state :continue)
                      (list 1 17 1 :r (c3-rme08-attributes 3/2) :continue)
                      (list 1 17 1 :r (c3-rme08-attributes 65538) :continue)
                      (list 1 17 1 :r (c3-rme08-attributes 2 :tail) '(value . :tail))
                      (list 1 17 1 :r (c3-rme08-attributes 1 :tail) '(value . :tail)))))
    (c3-logical-certificate source state)
    (c3-logical-certificate (namestring (merge-pathnames "top-level-memory.lisp" source)) state)
    (c3-logical-certificate
     (namestring (truename (merge-pathnames "../utils/segmentation-structures.lisp" source))) state)
    (unless (and (eq (car body) 'if)
                 (equal (c3-schema-body 'x86isa::seg-hidden-attri world)
                        (cons 'x86isa::seg-hidden-attri$a
                              (formals 'x86isa::seg-hidden-attri world))))
      (error "Unexpected logical RME08 branch or attribute wrapper"))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list rows
             (loop for args in cases collect
                   (append args (list (c3-rme08-permission-eval test formals args world)
                                      (c3-rme08-permission-eval projection formals args world)))))
       out)
      (terpri out))))
