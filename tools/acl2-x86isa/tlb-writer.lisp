;;; Export and observe the persistent logical TLB writer.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-export-tlb-writer (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (names '(x86isa::!tlb x86isa::!tlb$a x86isa::tlb-fix))
         (fix 'x86isa::x86-elem-fix)
         (cache '((0 . 0) (128 . 7) . :tlb))
         (stored (list (list (cons '(:tlb) cache))))
         (dotted (cons (car stored) :bad-tail))
         (other '((((:fault) . 13))))
         (cases (list (list cache nil) (list cache :bad) (list cache '((9)))
                      (list cache other) (list cache dotted)
                      (list :tlb stored) (list :tlb dotted)
                      (list nil stored) (list :bad dotted)
                      (list '((0 . 1)) stored) (list '(17 . :tlb) stored)
                      (list '((192 . 0) . :tlb) stored)
                      (list '((0 . -1) . :tlb) stored)
                      (list '((128 . #xffffffffff) . :tlb) dotted)
                      (list '((128 . #x10000000000) . :tlb) stored))))
    (c3-logical-certificate source state)
    (dolist (book '("state.lisp" "tlb.lisp"))
      (c3-logical-certificate (namestring (merge-pathnames book source)) state))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (loop for name in names
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             (list (c3-schema-signature fix world) (c3-schema-body fix world))
             (c3-schema-fix-branch world :tlb)
             (loop for (value x86) in cases
                   collect (list value x86
                                 (c3-schema-logical-call 'x86isa::tlb-fix (list value) world)
                                 (c3-schema-logical-call 'x86isa::!tlb$a (list value x86) world))))
       out)
      (terpri out))))
