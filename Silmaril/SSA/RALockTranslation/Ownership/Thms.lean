module

public import Silmaril.SSA.RALockTranslation.Ownership.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Ownership

/-! Exact representations of Neel Krishnaswami's heap resources by whole RA histories.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

omit [Infinite A] in
theorem supports_guard (I : HInv A (Val A)) : Supports (↑I.s : Set A) (guard I) :=
  Proofs.supports_guard I

omit [Infinite A] in
theorem supports_result {Q : Set (X × Heap A)} {s : Finset A} (hq : Supports (↑s : Set A) Q) :
    Supports (↑s : Set A) (result Q) :=
  Proofs.supports_result hq

omit [Infinite A] in
theorem supports_pre (l : A) {P : Set (Heap A)} {s : Finset A} (hp : Supports (↑s : Set A) P) :
    Supports (↑(insert l s) : Set A) (pre l P) :=
  Proofs.supports_pre l hp

/-- Every realizable witness of the pinned invariant is a finite heap. -/
theorem viewLock_sat {Srt : Type} {El : Srt → Type} [∀ s, Nominal A (El s)]
    (I : HInv A (Val A)) (l : A) (s : Srt) (e a : El s) (w : WStore A (Val A)) :
    w ∈ (viewLock I l s e).sat a ↔ a = e ∧ w ∈ pre l (guard I) :=
  Proofs.viewLock_sat I l s e a w

omit [Infinite A] in
/-- Joined representations have separate heap domains and distinct view keys. -/
theorem separate {p q w : WStore A (Val A)} {τ l : A} {h k : Heap A}
    (hp : p ∈ scA τ h.val) (hq : q ∈ scA l k.val) (hj : Join p q w) :
    τ ≠ l ∧ Join h k (h.union k) :=
  Proofs.separate hp hq hj

omit [Infinite A] in
/-- Precision transfers even when the heap footprints vary. The common view
and histories force agreement on every overlapping payload. -/
theorem determinate {l : A} {F : Fam A X (Heap A)} {G : Fam A X (WStore A (Val A))}
    (hl : ∀ a, G.sat a ⊆ pre l (F.sat a)) (hf : F.Determinate) : G.Determinate :=
  Proofs.determinate hl hf

end SSA.RALockTranslation
