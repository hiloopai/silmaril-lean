;;; Export logical physical writes and sample only the peripheral prefix.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-peripheral-logical-term
    (body world &optional
     (aliases '((x86isa::app-view . x86isa::app-view$a) (x86isa::!memi . x86isa::!memi$a)))
     (inline '(x86isa::wm-low-32$inline)))
  ;; Redirect the public stobj wrappers to their exported logical targets
  ;; and inline the one nested physical-write body in its own lexical scope.
  (cond ((atom body) body)
        ((eq (car body) 'quote) body)
        (t
         (let* ((op (car body))
                (logical-op
                  (cond ((consp op)
                         (list 'lambda (second op)
                               (c3-peripheral-logical-term (third op) world aliases inline)))
                        ((member op inline)
                         (list 'lambda (formals op world)
                               (c3-peripheral-logical-term (c3-schema-body op world) world aliases inline)))
                        ((assoc op aliases) (cdr (assoc op aliases)))
                        (t op))))
           (cons logical-op
                 (loop for arg in (cdr body)
                       collect (c3-peripheral-logical-term arg world aliases inline)))))))

(defun c3-peripheral-eval-body (name args world)
  (multiple-value-bind (errorp result)
      (ev-w (c3-peripheral-logical-term (c3-schema-body name world) world)
            (pairlis$ (formals name world) args)
            world nil nil t nil nil)
    (when errorp (error "Logical body evaluation failed for ~s" name))
    result))

(defun c3-peripheral-entry (field index val)
  (cons (cons field index) val))

(defun c3-export-peripheral-physical-write (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (root 'x86isa::x86-exec-peripherals)
         (wide 'x86isa::wm-low-64)
         (dword 'x86isa::wm-low-32$inline)
         (writer 'x86isa::!memi$a)
         (view 'x86isa::app-view$a)
         (timestamp 'x86isa::time-stamp-counter$a)
         (store-timestamp 'x86isa::!time-stamp-counter$a)
         (n64 'x86isa::n64$inline)
         (names (list wide dword 'x86isa::!memi writer
                      'bitops::part-select-width-low$inline 'ifix))
         (off (c3-peripheral-entry :app-view nil nil))
         (counter (c3-peripheral-entry :time-stamp-counter nil #x0102030405060707))
         (wrap (c3-peripheral-entry :time-stamp-counter nil #xFFFFFFFFFFFFFFFF))
         (old-byte (c3-peripheral-entry :mem 256 9))
         (sys (list (list off)))
         (counting (list (list off counter)))
         (dotted (cons (list off counter) :tail)))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (loop for name in names
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             (c3-schema-fix-branch world :mem)
             (loop for (address data object) in
                   (list (list 256 #x0102030405060708 sys)
                         (list 256 #x0102030405060708 dotted)
                         (list 256 0 (list (list off old-byte)))
                         (list -1 -1 sys) (list 3/2 3/2 sys)
                         (list :bad #xFF sys) (list 0 #c(7 1) sys)
                         (list 256 17 nil) (list 256 17 :bad)
                         (list 256 17 (list (list (c3-peripheral-entry :app-view nil 0)))))
                   collect (list address data object
                                 (c3-peripheral-eval-body dword (list address data object) world)
                                 (c3-peripheral-eval-body wide (list address data object) world)))
             (loop for (index data object) in
                   (list (list 256 -1 sys) (list :bad 257 sys)
                         (list nil 3/2 nil) (list -3 #xBA sys)
                         (list 256 0 (list (list off old-byte)))
                         (list 256 0 :bad) (list 256 #x100 dotted))
                   collect (list index data object
                                 (c3-schema-logical-call writer (list index data object) world)))
             (loop for object in
                   (list nil :bad sys counting dotted (list (list off wrap)) (list (list off old-byte))
                         (list (list off (c3-peripheral-entry :time-stamp-counter nil -1)))
                         (list (list (c3-peripheral-entry :app-view nil 0))))
                   for original-view = (c3-schema-logical-call view (list object) world)
                   for next = (c3-schema-logical-call n64
                              (list (1+ (c3-schema-logical-call timestamp (list object) world))) world)
                   for updated = (c3-schema-logical-call store-timestamp (list next object) world)
                   for updated-view = (c3-schema-logical-call view (list updated) world)
                   collect (list object original-view updated-view
                                 (cond (original-view
                                        (c3-peripheral-eval-body root (list object) world))
                                       (updated-view updated)
                                       (t (c3-peripheral-eval-body wide (list 256 next updated) world))))))
       out)
      (terpri out))))
