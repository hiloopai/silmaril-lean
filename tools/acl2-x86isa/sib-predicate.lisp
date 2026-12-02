;;; Export only the logical SIB predicate and its two generated projections.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-export-sib-predicate (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (predicate 'x86isa::x86-decode-sib-p)
         (names (list predicate 'x86isa::modr/m->mod$inline
                      'x86isa::modr/m->r/m$inline 'x86isa::modr/m-fix$inline)))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (loop for name in names
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             (loop for (byte addr16) in
                   '((4 nil) (68 nil) (132 nil) (196 nil) (5 nil)
                     (4 t) (4 0) (4 :non-nil) (260 nil) (-124 nil)
                     (nil nil) (4/3 nil) (:bad nil) ((4 . 0) nil))
                   collect (append (list byte addr16)
                                   (loop for name in names
                                         collect (c3-schema-logical-call
                                                  name (if (eq name predicate)
                                                           (list byte addr16)
                                                         (list byte))
                                                  world)))))
       out)
      (terpri out))))
