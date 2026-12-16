module

public import Silmaril.SSA.RALockTranslation.Execution.Thms
public import Silmaril.SSA.RALockTranslation.Limits.Thms
import Silmaril.Proofs.SSA.RALockTranslation.Read

/-! Reflection of heap assertions by Neel Krishnaswami's RA lock
protocol for a read. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {x l τ : A}
  {P : Set (Heap A)} {Q : Set (Val A × Heap A)} {s : Finset A} {F : Fam A Unit (Heap A)}

omit [Infinite A] in
/-- Two exact owners can be initialized in one well-formed store iff
the view and history keys fit. Payloads need no disjointness. This
characterizes existence. Particular views must still fit together. -/
theorem compatible_iff (τ l : A) (h k : Heap A) :
    (star (scA τ h.val) (scA l k.val)).Nonempty ↔
      h.val τ = none ∧ k.val l = none ∧ Disjoint (insert τ h.dom) (insert l k.dom) :=
  Proofs.compatible_iff τ l h k

/-- Complete rule for local RA critical reads at fixed keys. Each
compatible input must contain the cell and satisfy the post with
its value and the unchanged private heap. -/
theorem guarded_read_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) Q) :
    (raLockM A (Val A) One).Triple (locked (El := One) (i := ()) (resource l F) l (headRead x) τ)
      (pre τ P) (result Q) ↔
    ∀ h ∈ P, ∀ k ∈ F.sat (), (star (scA τ h.val) (scA l k.val)).Nonempty →
      ∃ v, (h.union k).val x = some v ∧ (v, h) ∈ Q :=
  Proofs.guarded_read_iff hf hs

/-- The whole source triple for a critical read is equivalent to its
RA translation at all pairs of view keys. No bound on heap domains. -/
theorem guarded_read_all (hf : F.Determinate) (hs : Supports (↑s : Set A) Q) :
    (heapThreads A).Triple (heapSection F (headRead x)) P Q ↔
    ∀ l τ, (raLockM A (Val A) One).Triple
      (locked (El := One) (i := ()) (resource l F) l (headRead x) τ) (pre τ P) (result Q) :=
  Proofs.guarded_read_all hf hs

/-- At distinct keys clear of the head, the RA triple excluding b
holds precisely when a view key prevents allocation of its cell. -/
theorem pointer_ra (x b l τ : A) (hb : b ≠ x) (hl : l ≠ x) (ht : τ ≠ x) (hne : τ ≠ l) :
    (raLockM A (Val A) One).Triple
      (locked (El := One) (i := ()) (resource l (listFam x)) l (headRead x) τ)
      (pre τ {Heap.empty}) (result (exceptName b)) ↔ b = τ ∨ b = l :=
  Proofs.pointer_ra x b l τ hb hl ht hne

end SSA.RALockTranslation
