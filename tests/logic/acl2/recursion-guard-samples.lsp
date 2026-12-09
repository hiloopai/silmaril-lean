; A non-mutual list recursion with a verified guard, and a weaker guard that fails verification.
(in-package "ACL2")

; Copy a proper list. ACL2 admits it with the measure (ACL2-COUNT X) and verifies its guard:
; ENDP, CAR and CDR need a CONSP or NIL argument, and the recursive call needs
; (TRUE-LISTP (CDR X)).
(defun sil-copy (x)
  (declare (xargs :guard (true-listp x) :verify-guards t))
  (if (endp x)
      nil
    (cons (car x) (sil-copy (cdr x)))))

; The same body under the weaker guard (LISTP X), admitted without guard verification.
(defun sil-copy-weak (x)
  (declare (xargs :guard (listp x) :verify-guards nil))
  (if (endp x)
      nil
    (cons (car x) (sil-copy-weak (cdr x)))))

; Its guard verification is submitted to ACL2, which fails it: (LISTP X) does not give the
; recursive call's guard (LISTP (CDR X)).
(assign recursion-guard-attempts '((verify-guards sil-copy-weak)))
(ld (f-get-global 'recursion-guard-attempts state) :ld-error-action :continue)
(assign recursion-guard-classes
  (list (getpropc 'sil-copy 'symbol-class nil (w state))
        (getpropc 'sil-copy-weak 'symbol-class nil (w state))))
