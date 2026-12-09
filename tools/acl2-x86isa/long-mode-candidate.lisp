;;; Observe the logical 64-bit address candidate and the selected bounds reader.
(in-package "ACL2")

(load (merge-pathnames "peripheral-physical-write.lisp" *load-truename*))

(defun c3-long-mode-candidate-term (parent)
  (destructuring-bind (operator test fs-or-gs ordinary) (second (third parent))
    (destructuring-bind (binder bounds-call effective) fs-or-gs
      (unless (and (eq operator 'if)
                   (eq (car bounds-call) 'x86isa::segment-base-and-bounds$inline))
        (error "Unexpected 64-bit candidate projection"))
      (list operator test (list binder 'c3-bounds effective) ordinary))))

(defun c3-long-mode-eval (body formals actuals world)
  (multiple-value-bind (errorp value)
      (ev-w body (pairlis$ formals actuals) world nil nil t nil nil)
    (when errorp (error "Logical 64-bit address observation failed: ~s" value))
    value))

(defun c3-long-mode-msrs (fs gs &optional tail)
  (let ((entries (list (cons (cons :msr 1) fs) (cons (cons :msr 2) gs))))
    (cons (sort entries #'<< :key #'car) tail)))

(defun c3-export-long-mode-candidate (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (names '(x86isa::ea-to-la$inline x86isa::segment-base-and-bounds$inline
                  x86isa::n64$inline x86isa::i64$inline hide x86isa::msri x86isa::msri$a))
         (rows (loop for name in names
                     collect (list (c3-schema-signature name world) (c3-schema-body name world))))
         (parent (second (first rows)))
         (bounds (third (second (second rows))))
         (wide (expt 2 64))
         (half (expt 2 63))
         (both (c3-long-mode-msrs 1 (1- half)))
         (pure-cases (list (list 17 1 '(99 0 0)) (list :address :segment '(99 0 0))
                           (list 7 4 '(2 0 0)) (list -1 5 '(1 0 0))
                           (list -1 4 '(0 0 0)) (list 1 4 (list (1- half) 0 0))
                           (list -1 5 (list half 0 0)) (list 1 5 (list (1- wide) 0 0))
                           (list wide 4 (list 7 0 0)) (list (+ wide 2) 5 '(3 :ignored . :tail))
                           (list 1/2 4 '(3 0 0)) (list :address 5 '(3 0 0))
                           (list 9 4 nil) (list 9 5 :bounds)
                           (list 9 5 '(1/2 0 0)) (list 9 4 '(:base 0 0))
                           (list 1 9/2 '(42 0 0)) (list 1 4 '(2 . :tail))))
         (reader-cases (list (list 4 both) (list 5 both) (list 1 both) (list :segment both)
                             (list 4 nil) (list 5 :object)
                             (list 4 (c3-long-mode-msrs 4 5 :tail))
                             (list 5 (c3-long-mode-msrs 1/2 5))
                             (list 4 (c3-long-mode-msrs wide 5))))
         (aliases '((x86isa::msri . x86isa::msri$a))))
    (c3-logical-certificate source state)
    (c3-logical-certificate (namestring (merge-pathnames "segmentation.lisp" source)) state)
    (unless (equal (c3-schema-body 'x86isa::msri world)
                   (cons 'x86isa::msri$a (formals 'x86isa::msri world)))
      (error "Unexpected public MSRI wrapper"))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list rows
             (loop for args in pure-cases
                   collect (append args (list
                     (c3-long-mode-eval (c3-long-mode-candidate-term parent)
                                        '(x86isa::eff-addr x86isa::seg-reg c3-bounds) args world))))
             (loop for args in reader-cases
                   collect (append args (list
                     (c3-long-mode-eval (c3-peripheral-logical-term bounds world aliases nil)
                                        '(x86isa::seg-reg x86isa::x86) args world)))))
       out)
      (terpri out))))
