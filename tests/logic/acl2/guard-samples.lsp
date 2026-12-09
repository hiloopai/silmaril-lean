; Tiny synthetic definitions for guard obligations. Leaves use translated function syntax.
(in-package "ACL2")

(defun silmaril-guard-add (x y)
  (declare (xargs :guard (if (acl2-numberp x) (acl2-numberp y) 'nil)))
  (binary-+ x y))

(defun silmaril-guard-cond (x)
  (declare (xargs :guard t))
  (if (acl2-numberp x) (binary-+ x '1) '0))

(defun silmaril-guard-let (x)
  (declare (xargs :guard (acl2-numberp x)))
  (b* ((z (binary-+ x '1))) (binary-+ z z)))

(defun silmaril-guard-list (x)
  (declare (xargs :guard t))
  (if (consp x) (car x) 'nil))

; ACL2 does not verify this guard: its conjecture is (acl2-numberp x).
(defun silmaril-guard-bad (x)
  (declare (xargs :guard t :verify-guards nil))
  (binary-+ x '1))

(assign guard-samples nil)
