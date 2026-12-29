;;; Observe the logical no-TLB dispatch with supplied CTRI and PML4 results.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-walk-list-term (values)
  (if (endp values) '(quote nil)
    (list 'cons (car values) (c3-walk-list-term (cdr values)))))

(defun c3-walk-boundary-observation (term ctr flag physical)
  (cond ((atom term) term)
        ((eq (car term) 'quote) term)
        ((eq (car term) 'x86isa::app-view)
         (cons 'x86isa::app-view$a (cdr term)))
        ((eq (car term) 'x86isa::ctri) (list 'quote ctr))
        ((eq (car term) 'x86isa::ia32e-la-to-pa-pml4-table)
         ;; A probe returning :flag/:physical and the actual argument list as state.
         (list 'cons (list 'quote flag)
               (list 'cons (list 'quote physical) (list 'cons (c3-walk-list-term (cdr term)) '(quote nil)))))
        (t (mapcar (lambda (child) (c3-walk-boundary-observation child ctr flag physical)) term))))

(defun c3-export-no-tlb-walk-boundary (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (internal 'x86isa::ia32e-la-to-pa-without-tlb-internal)
         (definitions (loop for name in
                            (list 'x86isa::ia32e-la-to-pa-without-tlb internal
                                  'x86isa::cr3bits->pdb$inline 'x86isa::cr3bits-fix$inline
                                  'x86isa::ia32e-la-to-pa-pml4-table)
                            collect (list (c3-schema-signature name world) (c3-schema-body name world))))
         (formals (formals internal world))
         (body (c3-schema-body internal world))
         (system '((((:app-view)))))
         (bad-tail (cons (car system) :tail))
         (cases (list (list 9 :r system #x123456789ab nil 1)
                      (list #x800000000000 :w system -1 nil 3)
                      (list #x1000000000007 :x system #xffffffffffffffff :fault 19)
                      (list 3/2 :unknown system 3/2 nil :value)
                      (list -1 'r bad-tail #x1000 0 55)
                      (list :bare '(:x) system :bad nil nil)
                      (list 1 :x nil #x1000 nil 1)
                      (list 1 :r :bad -1 :fault 11)
                      (list 1 :w '((((:app-view) . 0))) 0 nil 7))))
    (c3-logical-certificate source state)
    (c3-logical-certificate (namestring (merge-pathnames "paging.lisp" source)) state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list definitions
             (loop for (linear access x86 ctr flag physical) in cases
                   for args = (list linear 1 0 1 0 1 0 access 3 x86)
                   for probe = (c3-walk-boundary-observation body ctr flag physical)
                   collect (multiple-value-bind (errorp result)
                               (ev-w probe (pairlis$ formals args) world nil nil t nil nil)
                             (when errorp (error "Logical PML4 boundary probe failed: ~s" result))
                             (append args (list (member-equal access '(:r :w :x)) ctr flag physical result)))))
       out)
      (terpri out))))
