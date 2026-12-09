;;; Observe the certified logical clock and the prefix through that phase.
(in-package "ACL2")

(load (merge-pathnames "peripheral-physical-write.lisp" *load-truename*))

(defun c3-clock-lambda-body (application)
  (third (first application)))

(defun c3-clock-projections (body state-formal)
  (let* ((phase (copy-tree body))
         (tick (fourth (c3-clock-lambda-body phase)))
         (store (c3-clock-lambda-body tick))
         (physical (c3-clock-lambda-body store))
         (clock (c3-clock-lambda-body physical))
         (tty (c3-clock-lambda-body clock)))
    (setf (third (first tty)) state-formal)
    (values clock phase)))

(defun c3-clock-ev (term parameter object world &optional extra-aliases extra-bodies)
  (let ((aliases (append extra-aliases
                         '((x86isa::app-view . x86isa::app-view$a)
                          (x86isa::time-stamp-counter . x86isa::time-stamp-counter$a)
                          (x86isa::!time-stamp-counter . x86isa::!time-stamp-counter$a)
                          (x86isa::last-clock-event . x86isa::last-clock-event$a)
                          (x86isa::!last-clock-event . x86isa::!last-clock-event$a)
                          (x86isa::rflags . x86isa::rflags$a)
                          (x86isa::memi . x86isa::memi$a)
                          (x86isa::!memi . x86isa::!memi$a)
                          (x86isa::inhibit-interrupts-one-instruction . x86isa::inhibit-interrupts-one-instruction$a)
                          (x86isa::fault . x86isa::fault$a)
                          (x86isa::!fault . x86isa::!fault$a)))))
    (dolist (pair aliases)
      (unless (equal (c3-schema-body (car pair) world)
                     (cons (cdr pair) (formals (car pair) world)))
        (error "Unexpected public wrapper ~s" (car pair))))
    (multiple-value-bind (errorp result)
        (ev-w (c3-peripheral-logical-term
               term world aliases (append extra-bodies '(x86isa::wm-low-64 x86isa::wm-low-32$inline)))
              (list (cons parameter object)) world nil nil t nil nil)
      (when errorp (error "Logical clock observation failed"))
      result)))

(defun c3-clock-state (count &key (flags 514) (enabled 1) inhibit fault tail)
  (let ((entries (list (c3-peripheral-entry :app-view nil nil))))
    (unless (eql count 0) (push (c3-peripheral-entry :last-clock-event nil count) entries))
    (unless (eql flags 2) (push (c3-peripheral-entry :rflags nil flags) entries))
    (unless (eql enabled 0) (push (c3-peripheral-entry :mem 264 enabled) entries))
    (when inhibit (push (c3-peripheral-entry :inhibit-interrupts-one-instruction nil inhibit) entries))
    (when fault (push (c3-peripheral-entry :fault nil fault) entries))
    (cons (sort entries #'<< :key #'car) tail)))

(defun c3-export-peripheral-clock (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (root 'x86isa::x86-exec-peripherals)
         (parameter (first (formals root world)))
         (names '(x86isa::last-clock-event x86isa::last-clock-event$a
                  x86isa::!last-clock-event x86isa::!last-clock-event$a
                  x86isa::rflags x86isa::rflags$a x86isa::memi x86isa::memi$a
                  x86isa::!fault x86isa::!fault$a
                  x86isa::rflagsbits->intf$inline x86isa::rflagsbits-fix$inline))
         (on (c3-clock-state 100001))
         (bad (c3-clock-state 3/2)))
    (c3-logical-certificate source state)
    (multiple-value-bind (clock phase) (c3-clock-projections (c3-schema-body root world) parameter)
      (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
        (c3-json-term
         (list (loop for name in names
                     collect (list (c3-schema-signature name world) (c3-schema-body name world)))
               (loop for field in '(:last-clock-event :fault) collect (c3-schema-fix-branch world field))
               (list clock phase)
               (loop for object in
                     (list nil :bad on bad (c3-clock-state 100000) (c3-clock-state 99999)
                           (c3-clock-state 100001 :flags 2) (c3-clock-state 100001 :enabled 0)
                           (c3-clock-state 100001 :inhibit t)
                           (c3-clock-state 100001 :fault 0)
                           (c3-clock-state 100001 :fault '(:pending))
                           (c3-clock-state 100001 :flags -1)
                           (c3-clock-state 100001 :tail :tail)
                           (c3-clock-state #x10000000000000000 :enabled 0))
                     collect (list object (c3-clock-ev clock parameter object world)
                                   (c3-clock-ev phase parameter object world)))
               (loop for value in (list 0 512 1024 -1 #x100000200 nil 1025/2 #c(512 1) '(512 . 0))
                     collect (list value (c3-schema-logical-call 'x86isa::rflagsbits->intf$inline
                                                                 (list value) world)))
               (loop for (value object) in
                     (list (list 0 on) (list -1 on) (list 3/2 on) (list :bad bad)
                           (list 17 :bad) (list nil (c3-clock-state 1 :fault :pending))
                           (list 0 (c3-clock-state 1 :tail :tail)))
                     collect (list value object
                                   (c3-schema-logical-call 'x86isa::!last-clock-event$a (list value object) world)
                                   (c3-schema-logical-call 'x86isa::!fault$a (list value object) world))))
         out)
        (terpri out)))))
