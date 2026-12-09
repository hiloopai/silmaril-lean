; An MV-LET caller of the checked multiple-value SIL-TOY function SIL-TOY-PEEK-BUMP.
(in-package "ACL2")

(defstobj sil-toy
  (toy-scalar :type integer :initially -2)
  (toy-cells :type (array integer (3)) :initially 7))

; The callee, as in tests/logic/acl2/stobj-mv-samples.lsp.
(defun sil-toy-peek-bump (sil-toy)
  (declare (xargs :stobjs sil-toy :guard t))
  (let ((v (toy-scalar sil-toy)))
    (let ((sil-toy (update-toy-scalar (binary-+ '1 v) sil-toy)))
      (mv v sil-toy))))

; Bump, then restore the old scalar.
(defun sil-toy-peek-restore (sil-toy)
  (declare (xargs :stobjs sil-toy :guard t))
  (mv-let (old sil-toy) (sil-toy-peek-bump sil-toy)
    (let ((sil-toy (update-toy-scalar old sil-toy)))
      sil-toy)))

; Three misuses. Every binder is used, so no declarations are needed. Each is submitted to ACL2,
; which rejects it.
(assign stobj-mvlet-attempts
  '((defun sil-toy-keep (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (mv-let (old new) (sil-toy-peek-bump sil-toy)
        (cons old new)))
    (defun sil-toy-drop (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (mv-let (old sil-toy) (sil-toy-peek-bump sil-toy)
        (binary-+ old (toy-scalar sil-toy))))
    (defun sil-toy-whole (sil-toy)
      (declare (xargs :stobjs sil-toy))
      (let ((both (sil-toy-peek-bump sil-toy))) both))))
(ld (f-get-global 'stobj-mvlet-attempts state) :ld-error-action :continue)
(assign stobj-mvlet-admitted
  (list (function-symbolp 'sil-toy-keep (w state)) (function-symbolp 'sil-toy-drop (w state))
        (function-symbolp 'sil-toy-whole (w state))))
