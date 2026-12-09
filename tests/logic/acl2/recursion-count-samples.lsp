; A proper-list count: a recursive result inside a BINARY-+ context, with a verified guard.
(in-package "ACL2")

(defun sil-count (x)
  (declare (xargs :guard (true-listp x) :verify-guards t))
  (if (endp x)
      0
    (+ 1 (sil-count (cdr x)))))

; Two definitions submitted to ACL2, which rejects both: the first recurses on X itself, so
; ACL2-COUNT does not decrease; the second nests a recursive call inside the recursive call's
; argument.
(assign recursion-count-attempts
  '((defun sil-count-stuck (x)
      (declare (xargs :guard (true-listp x)))
      (if (endp x) 0 (+ 1 (sil-count-stuck x))))
    (defun sil-count-nested (x)
      (declare (xargs :guard (true-listp x)))
      (if (endp x) 0 (+ 1 (sil-count-nested (sil-count-nested (cdr x))))))))
(ld (f-get-global 'recursion-count-attempts state) :ld-error-action :continue)
(assign recursion-count-admitted
  (list (function-symbolp 'sil-count-stuck (w state))
        (function-symbolp 'sil-count-nested (w state))))
