;;; Export logical PML4 entry fields and the original post-read call binders.
(in-package "ACL2")

(load (merge-pathnames "cache-lookup.lisp" *load-truename*))

(defun c3-pml4-fields-body (application)
  (third (car application)))

(defun c3-pml4-fields-actual (name application)
  (cdr (assoc-eq name (pairlis$ (cadar application) (cdr application)))))

(defun c3-pml4-field-actuals (body)
  (let ((scope (third (c3-pml4-fields-body body)))
        (actuals nil))
    (dotimes (i 4) (setf scope (c3-pml4-fields-body scope)))
    (dolist (name '(x86isa::u/s-all x86isa::r/w-all x86isa::x/d-all))
      (push (c3-pml4-fields-actual name scope) actuals)
      (setf scope (c3-pml4-fields-body scope)))
    (setf scope (c3-pml4-fields-body scope)) ; MARKING-VIEW?
    (push (c3-pml4-fields-actual 'mv scope) actuals)
    (setf scope (c3-pml4-fields-body scope))
    (push (c3-pml4-fields-actual 'x86isa::fault-flg scope) actuals)
    (push (c3-pml4-fields-actual 'x86isa::x86 scope) actuals)
    (setf scope (fourth (c3-pml4-fields-body scope)))
    (push (c3-pml4-fields-actual 'x86isa::page-dir-ptr-table-base-addr scope) actuals)
    (push (c3-pml4-fields-actual 'mv (c3-pml4-fields-body scope)) actuals)
    (nreverse actuals)))

(defun c3-export-pml4-entry-fields (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (parent 'x86isa::ia32e-la-to-pa-pml4-table)
         (names '(x86isa::page-user-supervisor x86isa::page-read-write x86isa::page-execute-disable
                  x86isa::ia32e-page-tablesbits->u/s$inline
                  x86isa::ia32e-page-tablesbits->r/w$inline
                  x86isa::ia32e-page-tablesbits->xd$inline
                  x86isa::ia32e-pml4ebits->pdpt$inline
                  x86isa::ia32e-page-tablesbits-fix x86isa::ia32e-pml4ebits-fix))
         (cases (list 0 2 4 6 (expt 2 63) (+ (expt 2 63) 6)
                      (ash #x123456789a 12) (1- (expt 2 52)) (expt 2 52)
                      (1- (expt 2 64)) (+ (expt 2 64) 6) -1
                      nil :entry 3/2 '(entry . :tail)))
         (body (c3-schema-body parent world)))
    (c3-logical-certificate source state)
    (dolist (book '("paging.lisp" "../utils/paging-structures.lisp"))
      (c3-logical-certificate (namestring (truename (merge-pathnames book source))) state))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (list (c3-schema-signature parent world) body)
             (loop for name in names collect
                   (list (c3-schema-signature name world) (c3-schema-body name world)))
             (c3-pml4-field-actuals body)
             (loop for entry in cases collect
                   (cons entry
                         (loop for name in (subseq names 0 7)
                               collect (c3-cache-logical-body name (list entry) world)))))
       out)
      (terpri out))))
