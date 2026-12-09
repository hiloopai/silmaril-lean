;;; Observe the logical cache lookup on supplied keys, cache objects, and states.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-cache-lookup-state (cache)
  (list (list (cons '(:tlb) cache))))

;; Evaluate the certified logic instead of entering the fast-alist or live-stobj wrapper.
(defun c3-cache-logical-body (name args world)
  (multiple-value-bind (errorp result)
      (ev-w (c3-schema-body name world) (pairlis$ (formals name world) args) world nil nil t nil nil)
    (when errorp (error "Logical cache fixture call failed for ~s: ~s" name result))
    result))

(defun c3-export-cache-lookup (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (parent 'x86isa::ia32e-la-to-pa)
         (names '(hons-equal hons-assoc-equal hons-get x86isa::tlb x86isa::tlb$a))
         (ordinary '((64 . 7) (0 . 0) (64 . 9) . :tlb))
         (lookup-cases
          (list (list 64 ordinary) (list 0 ordinary) (list 1 ordinary)
                (list 0 :tlb) (list 0 17)
                (list nil '(:bad (nil . 5) . :tail))
                (list nil '(nil (nil . 5) . :tail))
                (list :key '((:key) (:key . 11) . :tail))
                (list '(1 . 2) '(((1 . 2) . 6) . :tail))
                (list 1/2 '((1/2 . :value) . :tail))))
         (state-cases
          (list (list 17 64 (c3-cache-lookup-state ordinary) :miss)
                (list 17 0 (c3-cache-lookup-state ordinary) :miss)
                (list 17 128 (c3-cache-lookup-state ordinary) :miss)
                (list 17 0 nil :miss)
                (list 17 0 :bad :miss)
                (list 17 0 (c3-cache-lookup-state '((0 . -1) . :tlb)) :miss)
                (list 17 0 (cons (car (c3-cache-lookup-state ordinary)) :bad) :miss)
                (list 3/2 64 (c3-cache-lookup-state ordinary) '(miss . :tail))))
         (wrap 'x86isa::tlb))
    (c3-logical-certificate source state)
    (dolist (book '("paging.lisp" "tlb.lisp"))
      (c3-logical-certificate (namestring (merge-pathnames book source)) state))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (list (c3-schema-signature parent world) (c3-schema-body parent world))
             (loop for name in names collect
                   (list (c3-schema-signature name world) (c3-schema-body name world)))
             (loop for (key cache) in lookup-cases collect
                   (list key cache (c3-cache-logical-body 'hons-get (list key cache) world)))
             (loop for (linear key x86 miss) in state-cases collect
                   (let* ((cache (c3-cache-logical-body wrap (list x86) world))
                          (entry (cdr (c3-cache-logical-body 'hons-get (list key cache) world)))
                          (result (if entry
                                      (list nil (c3-schema-logical-call 'logapp (list 12 linear entry) world)
                                            x86)
                                    miss)))
                     (list linear key x86 miss cache entry result))))
       out)
      (terpri out))))
