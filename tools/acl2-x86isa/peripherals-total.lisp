;;; Observe the complete logical transition using only translated bodies.
(in-package "ACL2")

(load (merge-pathnames "peripheral-clock.lisp" *load-truename*))
(load (merge-pathnames "peripheral-tty.lisp" *load-truename*))

(defun c3-peripherals-state (&key input output send pending byte event tail
                              (view nil) (count (if event 100001 2)))
  (let* ((state (c3-clock-state count :enabled (if event 1 0)))
         (entries (if view (remove :app-view (car state) :key #'caar) (car state))))
    (dolist (pair (list (list :tty-in nil input) (list :tty-out nil output)
                        (list :mem 1016 byte) (list :mem 1017 send)
                        (list :mem 1019 pending)))
      (when (third pair) (push (apply #'c3-peripheral-entry pair) entries)))
    (cons (sort entries #'<< :key #'car) tail)))

(defun c3-export-peripherals-total (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (root 'x86isa::x86-exec-peripherals)
         (formals (formals root world))
         (parameter (first formals))
         (body (c3-schema-body root world))
         (aliases (c3-tty-aliases))
         (inline '(x86isa::read-tty x86isa::write-tty)))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (c3-schema-signature root world) body
             (loop for name in inline
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             (loop for object in
                   (list nil :bad
                         (c3-peripherals-state :view t :send 1 :byte 65 :input '(66))
                         (c3-peripherals-state)
                         (c3-peripherals-state :pending 1 :input '(9))
                         (c3-peripherals-state :send 1 :byte 65 :output '(64) :pending 7)
                         (c3-peripherals-state :send 1 :input '(0 255))
                         (c3-peripherals-state :input '(255))
                         (c3-peripherals-state :send 5 :byte 1 :input '(2) :event t)
                         (c3-peripherals-state :send 5 :byte 1 :input '(2) :tail :tail)
                         (c3-peripherals-state :send 5 :byte -1 :input '(256))
                         (c3-peripherals-state :send 5 :output '(1 . :bad))
                         (c3-peripherals-state :count #x10000000000000000))
                   collect (list object (c3-clock-ev body parameter object world aliases inline))))
       out)
      (terpri out))))
