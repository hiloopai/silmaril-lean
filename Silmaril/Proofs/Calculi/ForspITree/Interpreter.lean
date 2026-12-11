module

public import Silmaril.Calculi.ForspITree.Thms
public import Silmaril.Calculi.ForspMeta.Thms

/-! # Observe the proved self-interpreter through unbounded trees -/

public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp
open ForspTyped.Partial (result)

variable {S D P W : Type} [DecidableEq S] {g : Rules S W} {spec : PrimSpec S D P W}
variable {c : ListConfig S D P W} {v : Outcome S D P W} {n : Nat}
variable {u : Outcome ForspMeta.Name (ForspMeta.Cell S D P W) ForspMeta.Op Unit}

theorem hostReturns :
    Returns (ForspMeta.liftPrim g spec) (denote ForspMeta.rules (ForspMeta.start n c)) u ↔
      ∃ r, Within g spec n c r ∧ ForspMeta.returned r = result u := by
  rw [returns_iff]
  constructor
  · rintro ⟨i, hi⟩
    apply (ForspMeta.host_within_iff g spec n c _ (Nat.le_max_right i _)).mp
    exact ⟨i, Nat.le_max_left .., hi, .inr (by cases u <;> trivial)⟩
  · intro h
    obtain ⟨i, _, hi, _⟩ := (ForspMeta.host_within_iff g spec n c _ (Nat.le_refl _)).mpr h
    exact ⟨i, hi⟩

theorem guestReturns :
    Returns spec (denote g c) v ↔ ∃ n u,
      Returns (ForspMeta.liftPrim g spec) (denote ForspMeta.rules (ForspMeta.start n c)) u ∧
      ForspMeta.decode (result u) = some (result v) := by
  rw [returns_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hw : Within g spec n c (result v) := ⟨n, Nat.le_refl _, hn, .inl rfl⟩
    obtain ⟨st, ⟨i, _, hi, _⟩, he⟩ :=
      (ForspMeta.realizes_rel g spec n _ c _ (Nat.le_refl _)).mp hw
    exact ⟨n, .ok st, returns_iff.mpr ⟨i, hi⟩, he⟩
  · rintro ⟨n, u, hu, he⟩
    obtain ⟨r, ⟨i, _, hi, _⟩, hr⟩ := hostReturns.mp hu
    rw [← hr] at he
    exact ⟨i, Option.some.inj he ▸ hi⟩

end Silmaril.Calculi.ForspITree.Proofs
