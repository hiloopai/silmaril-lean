; Tiny synthetic mbe definitions. Leaves use translated function syntax.
(in-package "ACL2")

; The guard makes CAR safe; the :logic code tests CONSP.
(defun silmaril-mbe-car (x)
  (declare (xargs :guard (if (consp x) 't (equal x 'nil))))
  (mbe :logic (if (consp x) (car x) 'nil) :exec (car x)))

; The :exec code X equals the :logic code (IFIX X) only under the guard (INTEGERP X).
(defun silmaril-mbe-fix (x)
  (declare (xargs :guard (integerp x)))
  (mbe :logic (ifix x) :exec x))

; Guard T. The :logic code (CAR X) is never executed, so its guard is not an obligation.
(defun silmaril-mbe-logic (x)
  (declare (xargs :guard t))
  (mbe :logic (car x) :exec (if (consp x) (car x) 'nil)))

; ACL2 cannot verify this guard: the branches differ. It is admitted without guard verification.
(defun silmaril-mbe-bad (x)
  (declare (xargs :guard (acl2-numberp x) :verify-guards nil))
  (mbe :logic (binary-+ x '1) :exec (binary-+ x '2)))

(assign mbe-samples nil)
