; Multiple values carrying one SIL-TOY stobj. Stobj positions of MV must be the stobj variable.
(in-package "ACL2")

(defstobj sil-toy
  (toy-scalar :type integer :initially -2)
  (toy-cells :type (array integer (3)) :initially 7))

; Return the old scalar and the stobj with its scalar incremented.
(defun sil-toy-peek-bump (sil-toy)
  (declare (xargs :stobjs sil-toy :guard t))
  (let ((v (toy-scalar sil-toy)))
    (let ((sil-toy (update-toy-scalar (binary-+ '1 v) sil-toy)))
      (mv v sil-toy))))

; Both branches of an IF return (mv datum sil-toy).
(defun sil-toy-reset (sil-toy)
  (declare (xargs :stobjs sil-toy :guard t))
  (if (equal (toy-scalar sil-toy) '0)
      (mv 'nil sil-toy)
    (let ((sil-toy (update-toy-scalar '0 sil-toy)))
      (mv 't sil-toy))))

; Three MV misuses. Each is submitted to ACL2, which rejects it.
(assign stobj-mv-attempts
  '((defun sil-toy-twice (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (mv sil-toy sil-toy))
    (defun sil-toy-mixed (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (if (equal (toy-scalar sil-toy) '0) (mv '0 sil-toy) (mv sil-toy '0)))
    (defun sil-toy-listed (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (mv (cons sil-toy 'nil) sil-toy))))
(ld (f-get-global 'stobj-mv-attempts state) :ld-error-action :continue)
(assign stobj-mv-admitted
  (list (function-symbolp 'sil-toy-twice (w state)) (function-symbolp 'sil-toy-mixed (w state))
        (function-symbolp 'sil-toy-listed (w state))))
