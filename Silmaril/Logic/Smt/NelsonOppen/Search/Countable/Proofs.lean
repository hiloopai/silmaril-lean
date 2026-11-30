module

public import Silmaril.Logic.Smt.NelsonOppen.Search.Countable.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Search.Thms
public import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Thms

public section

namespace Silmaril.Logic.Smt.NelsonOppen.CountableProofs

open Silmaril.Logic.Institution.Examples

theorem holds_inhabitedSentence {Sg : FOL.Signature} (M : FOL.Structure Sg) (s : Sg.S) :
    (inhabitedSentence s).Holds M ↔ Nonempty (M.carrier s) := by
  change (¬ ∀ ρ : Fin 1 → M.carrier s, (∀ i : Fin 0, HEq (ρ i.succ) (i.elim0 : M.carrier s)) →
    ¬ True) ↔ _
  constructor
  · intro h
    classical
    by_contra hn
    exact h fun ρ _ _ => hn ⟨ρ 0⟩
  · rintro ⟨x⟩ h
    exact h (fun _ => x) (fun i => i.elim0) trivial

private theorem arrangement_quantifierFree {Sg : FOL.Signature} [DecidableEq Sg.S] {k : Nat}
    {Γ : Fin k → Sg.S} (a : Arrangement Γ) : StableInfinite.QuantifierFree (a.formula (Sg := Sg)) := by
  unfold Arrangement.formula
  generalize Arrangement.pairs Γ = pairs
  induction pairs with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_, ih⟩
    unfold Arrangement.literal
    split <;> trivial

theorem augmented_quantifierFree {S : Type} {L : Language S} {k : Nat} {Γ : Fin k → S}
    [DecidableEq S] (a : Arrangement Γ) {Φ : List (FOL.Formula L.toFOL Γ)}
    (hΦ : ∀ φ ∈ Φ, StableInfinite.QuantifierFree φ) :
    ∀ φ ∈ a.augment Φ, StableInfinite.QuantifierFree φ := by
  intro φ hφ
  rcases List.mem_cons.mp hφ with rfl | hφ
  · let _ : DecidableEq L.toFOL.S := ‹DecidableEq S›
    exact arrangement_quantifierFree (Sg := L.toFOL) a
  · exact hΦ φ hφ

theorem satOn_nat {S : Type} {L : Language S} {k : Nat} {Γ : Fin k → S} {s : S}
    {T : Set (FOL.Sentence L.toFOL)} {Φ : List (FOL.Formula L.toFOL Γ)}
    (normalize : StableInfinite.NatModelProperty (Sg := L.toFOL) s T)
    (hQf : ∀ φ ∈ Φ, StableInfinite.QuantifierFree φ)
    (hs : SideSat (L := L) (withInhabitedSort s T) Γ Φ) :
    SatOn (fun _ => Nat) (withInhabitedSort s T) Γ Φ := by
  obtain ⟨M, ρ, hT, hΦ⟩ := hs
  have hn := (holds_inhabitedSentence M s).1 (hT _ (Or.inr rfl))
  obtain ⟨N, τ, hNat, hNT, hNΦ⟩ := normalize Φ hQf
    ⟨M, ρ, hn, fun φ hφ => hT φ (Or.inl hφ), hΦ⟩
  refine ⟨N, τ, ⟨?_, hNΦ⟩, ⟨fun t => Equiv.cast (hNat t)⟩⟩
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact hNT φ hφ
  · change φ = inhabitedSentence s at hφ
    subst φ
    exact (holds_inhabitedSentence N s).2 ((hNat s).symm ▸ ⟨0⟩)

end Silmaril.Logic.Smt.NelsonOppen.CountableProofs
