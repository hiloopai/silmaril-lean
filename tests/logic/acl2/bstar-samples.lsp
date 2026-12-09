; Tiny synthetic b* definitions. Leaves use translated function syntax, so b* is the only macro.
(in-package "ACL2")

(defun silmaril-bstar-bind (x y)
  (b* ((z (binary-+ x y))
       (w (cons z x)))
    (cons w y)))

(defun silmaril-bstar-when (x y)
  (b* ((z (binary-+ x '4))
       ((when (equal y 'nil)) z)
       (w (cons z y)))
    (cons w x)))

(defun silmaril-bstar-shadow (x)
  (b* ((x (cons x 'nil))
       (x (cons x 'nil)))
    x))

(defmacro bstar-case (fn &rest args)
  `(list ',fn (list ,@args) (,fn ,@args)))

; ACL2's own evaluation of the admitted definitions, including calls outside their guards.
(set-guard-checking :none)
(assign bstar-samples
  (list (bstar-case silmaril-bstar-bind 3 '(a))
        (bstar-case silmaril-bstar-when 3 nil)
        (bstar-case silmaril-bstar-when 3 '(nil))
        (bstar-case silmaril-bstar-shadow 'a)
        (bstar-case silmaril-bstar-shadow '(1 . 2))))
