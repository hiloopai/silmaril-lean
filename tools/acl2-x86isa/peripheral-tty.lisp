;;; Export and observe the translated logical buffer operations.
(in-package "ACL2")

(load (merge-pathnames "peripheral-physical-write.lisp" *load-truename*))

(defun c3-tty-aliases ()
  '((x86isa::tty-in . x86isa::tty-in$a)
    (x86isa::!tty-in . x86isa::!tty-in$a)
    (x86isa::tty-out . x86isa::tty-out$a)
    (x86isa::!tty-out . x86isa::!tty-out$a)))

(defun c3-tty-ev (name args world aliases)
  (multiple-value-bind (errorp result)
      (ev-w (c3-peripheral-logical-term (c3-schema-body name world) world aliases nil)
            (pairlis$ (formals name world) args)
            world nil nil t nil nil)
    (when errorp (error "Logical TTY observation failed for ~s" name))
    result))

(defun c3-tty-state (input output &optional tail)
  (let ((entries (list (c3-peripheral-entry :time-stamp-counter nil 9))))
    (when input (push (c3-peripheral-entry :tty-in nil input) entries))
    (when output (push (c3-peripheral-entry :tty-out nil output) entries))
    (cons (sort entries #'<< :key #'car) tail)))

(defun c3-export-peripheral-tty (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (aliases (c3-tty-aliases))
         (names (append '(x86isa::read-tty x86isa::write-tty x86isa::tty-buffer-fix)
                        (loop for (public . logical) in aliases append (list public logical))))
         (full (c3-tty-state '(0 255) '(3)))
         (bad (c3-tty-state '(256) '(3)))
         (bad-out (c3-tty-state '(0) '(3 . :bad)))
         (dotted (c3-tty-state '(7) '(8) :tail)))
    (c3-logical-certificate source state)
    (dolist (pair aliases)
      (unless (equal (c3-schema-body (car pair) world)
                     (cons (cdr pair) (formals (car pair) world)))
        (error "Unexpected public TTY wrapper ~s" (car pair))))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (loop for name in names
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             (loop for field in '(:tty-in :tty-out) collect (c3-schema-fix-branch world field))
             (loop for value in (list nil '(0 255) '(1 . 2) '(256) '(-1) '(1/2) '(nil) :bad)
                   collect (list value (c3-tty-ev 'x86isa::tty-buffer-fix (list value) world aliases)))
             (loop for object in (list nil :bad full bad bad-out dotted
                                       (c3-tty-state nil '(3)) (c3-tty-state '(255) nil))
                   collect (list object (c3-tty-ev 'x86isa::read-tty (list object) world aliases)))
             (loop for (byte object) in
                   (list (list 255 full) (list 0 full) (list -1 full) (list 256 full)
                         (list 3/2 full) (list nil full) (list :bad full)
                         (list 0 bad) (list 1 bad-out) (list 2 dotted)
                         (list 3 nil) (list 4 :bad))
                   collect (list byte object
                                 (c3-tty-ev 'x86isa::write-tty (list byte object) world aliases))))
       out)
      (terpri out))))
