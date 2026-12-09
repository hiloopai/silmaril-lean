; A mutual list recursion with verified guards, and an edited clique whose cross call drops the
; decrease.
(in-package "ACL2")

; SIL-EVENS collects the elements at even positions of a proper list; SIL-ODDS skips one element
; and continues with SIL-EVENS. Each calls the other on (CDR X).
(mutual-recursion
 (defun sil-evens (x)
   (declare (xargs :guard (true-listp x) :verify-guards t))
   (if (endp x)
       nil
     (cons (car x) (sil-odds (cdr x)))))
 (defun sil-odds (x)
   (declare (xargs :guard (true-listp x) :verify-guards t))
   (if (endp x)
       nil
     (sil-evens (cdr x)))))

; The same clique with SIL-ODDS-STUCK calling SIL-EVENS-STUCK on X itself, submitted to ACL2, which
; rejects it.
(assign recursion-mutual-attempts
  '((mutual-recursion
     (defun sil-evens-stuck (x)
       (declare (xargs :guard (true-listp x)))
       (if (endp x) nil (cons (car x) (sil-odds-stuck (cdr x)))))
     (defun sil-odds-stuck (x)
       (declare (xargs :guard (true-listp x)))
       (if (endp x) nil (sil-evens-stuck x))))))
(ld (f-get-global 'recursion-mutual-attempts state) :ld-error-action :continue)
(assign recursion-mutual-admitted
  (list (function-symbolp 'sil-evens-stuck (w state)) (function-symbolp 'sil-odds-stuck (w state))))
