;;; Export the certified logical byte setters and their common field update.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-export-packed-prefix-setters (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (setters '(x86isa::!evex-prefixes->byte0$inline x86isa::!evex-prefixes->byte1$inline
                    x86isa::!vex-prefixes->byte0$inline x86isa::!vex-prefixes->byte1$inline))
         (install 'bitops::part-install-width-low$inline)
         (names (append setters
                        (list 'x86isa::8bits-fix 'x86isa::evex-prefixes-fix$inline
                              'x86isa::vex-prefixes-fix$inline install 'logmask$inline 'ifix 'nfix))))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (loop for name in names
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             (loop for args in
                   '((#xAB #x12345678) (0 #xFFFFFFFF) (255 0) (#x100 0) (-1 -1)
                     (#x1AB #x123456789) (-258 -3) (1/2 #x12345678)
                     (:bad #x12345678) ((1 . 2) #x12345678) (4 nil)
                     (4 3/2) (4 :bad) (4 (1 . 2)))
                   collect (append args
                                   (loop for name in setters
                                         collect (c3-schema-logical-call name args world))))
             (loop for args in
                   '((5 17 3 2) (-1 -1 8 8) (0 -1 8 8)
                     (255 17 0 2) (255 17 -1 2) (255 17 1/2 2)
                     (255 17 3 -2) (255 17 3 1/2) (255 17 3 :bad)
                     (1/2 -1 5 2) (7 1/2 5 2) (-255 1 3 130))
                   collect (append args (list (c3-schema-logical-call install args world)))))
       out)
      (terpri out))))
