; A one-scalar use of the existing SIL-TOY stobj, with definitions ACL2 accepts or rejects.
(in-package "ACL2")

(defstobj sil-toy
  (toy-scalar :type integer :initially -2)
  (toy-cells :type (array integer (3)) :initially 7))

; A guarded update through the accessor and the updater.
(defun sil-toy-bump (sil-toy)
  (declare (xargs :stobjs sil-toy :guard t))
  (update-toy-scalar (binary-+ '1 (toy-scalar sil-toy)) sil-toy))

; Rebinding the stobj name to an updated stobj is accepted.
(defun sil-toy-rebind (sil-toy)
  (declare (xargs :stobjs sil-toy :guard t))
  (let ((sil-toy (update-toy-scalar '1 sil-toy))) (update-toy-scalar '2 sil-toy)))

; Accepted by translation but not guard-verified: NIL is not an integer.
(defun sil-toy-nil (sil-toy)
  (declare (xargs :stobjs sil-toy :verify-guards nil))
  (update-toy-scalar 'nil sil-toy))

; Three stobj-flow misuses. Each is submitted to ACL2, which rejects it.
(assign stobj-flow-attempts
  '((defun sil-toy-lose (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (toy-scalar (update-toy-scalar '1 sil-toy)))
    (defun sil-toy-fake (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (let ((sil-toy '(1 (2 3 4)))) (update-toy-scalar '1 sil-toy)))
    (defun sil-toy-wrap (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (cons (update-toy-scalar '1 sil-toy) 'nil))))
(ld (f-get-global 'stobj-flow-attempts state) :ld-error-action :continue)
(assign stobj-flow-admitted
  (list (function-symbolp 'sil-toy-lose (w state)) (function-symbolp 'sil-toy-fake (w state))
        (function-symbolp 'sil-toy-wrap (w state))))
