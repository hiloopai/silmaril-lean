module

public import Silmaril.SSA.MixedDerivations.Current.Defs

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] {V U : RA.View 𝔸}
  {a b z : Atomic.CMem 𝔸 F}

private theorem seen_left {a b z : Cells 𝔸 F} (h : Join a b z) (hz : Seen V z) : Seen V a := by
  intro i c hc
  cases e : b.val i with
  | none => exact hz i c ((FMap.join_val_right_none h e).trans hc)
  | some d =>
    obtain ⟨w, hw, he⟩ := FMap.join_val_some h hc e
    rw [← hw.2.2.2.1]
    exact hz i w he

/-- Overlapping shares agree on the first timestamp. -/
theorem seen_join {a b z : Cells 𝔸 F} (h : Join a b z) :
    Seen V z ↔ Seen V a ∧ Seen V b := by
  refine ⟨fun hz => ⟨seen_left h hz, seen_left (join_comm h) hz⟩, ?_⟩
  rintro ⟨ha, hb⟩ i c hc
  cases e : a.val i with
  | none => exact hb i c ((FMap.join_val_left_none h e).symm.trans hc)
  | some d =>
    cases e' : b.val i with
    | none => exact ha i c ((FMap.join_val_right_none h e').symm.trans hc)
    | some w =>
      have hcj := FMap.join_iff.mp h i
      rw [e, e', hc] at hcj
      rw [hcj.2.2.2.1]
      exact ha i d e

theorem Current.smul (h : Current V a) (π : FinPerm 𝔸) : Current (π • V) (π • a) := by
  refine ⟨h.1.smul π, ?_⟩
  intro i c hc
  change (π • a.2).val i = some c at hc
  rw [FMap.smul_val] at hc
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact h.2 _ d hd

omit [Infinite 𝔸] [Nominal 𝔸 F] in
theorem seen_single (i : 𝔸) (c : ACell F) : Seen V (FMap.single i c) ↔ c.t0 ≤ V.ts i := by
  refine ⟨fun h => h i c (FMap.val_single_self _ _), ?_⟩
  intro h j d he
  by_cases e : j = i
  · subst j
    rw [FMap.val_single_self] at he
    exact Option.some.inj he ▸ h
  · rw [FMap.val_single_of_ne e] at he
    cases he

end Silmaril.Proofs.SSA.MixedDerivations
