module

public import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Defs
import Silmaril.Proofs.Logic.Smt.NelsonOppen.StableInfinite.Translation
import Mathlib.ModelTheory.Skolem

public section

namespace Silmaril.Proofs.Logic.Smt.NelsonOppen.StableInfinite

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Smt.NelsonOppen.StableInfinite
open Cardinal
open scoped FirstOrder

variable {Sg : FOL.Signature}

theorem normalize [Subsingleton Sg.S] [Countable (language Sg).Symbols]
    (s : Sg.S) (M : FOL.Structure Sg) [Infinite (M.carrier s)]
    {k : ℕ} {Γ : Fin k → Sg.S} (ρ : ∀ i, M.carrier (Γ i)) :
    ∃ (N : FOL.Structure Sg) (e : ∀ t, N.carrier t ↪ M.carrier t)
      (ρ' : ∀ i, N.carrier (Γ i)),
      (∀ t, N.carrier t = ℕ) ∧ (∀ i, e (Γ i) (ρ' i) = ρ i) ∧
      (∀ {l : ℕ} {Ξ : Fin l → Sg.S} (φ : FOL.Formula Sg Ξ) (v : ∀ i, N.carrier (Ξ i)),
        φ.Holds N v ↔ φ.Holds M (fun i => e (Ξ i) (v i))) := by
  let sorts (t : Sg.S) : M.carrier t ≃ M.carrier s :=
    Equiv.cast (congrArg M.carrier (Subsingleton.elim t s))
  let : (language Sg).Structure (M.carrier s) := toMathlib M sorts
  let values := Set.range (fun i => sorts (Γ i) (ρ i))
  have hRange : #values ≤ #(Fin k) := mk_range_le
  have hValues := hRange.trans mk_le_aleph0
  have hLanguage : (language Sg).card ≤ ℵ₀ := mk_le_aleph0
  have hCarrier : ℵ₀ ≤ #(M.carrier s) := aleph0_le_mk _
  obtain ⟨E, hmem, hcard⟩ := (language Sg).exists_elementarySubstructure_card_eq
    values (ℵ₀ : Cardinal.{0}) le_rfl (by simpa only [lift_id] using hValues)
    (by simpa only [lift_id] using hLanguage) (by simpa only [lift_id] using hCarrier)
  have hNat : #E = #ℕ := by simpa [mk_nat] using hcard
  let q : E ≃ ℕ := (Cardinal.eq.mp hNat).some
  let P : (language Sg).Structure ℕ := q.inducedStructure
  let g : ℕ ↪ₑ[language Sg] M.carrier s :=
    E.subtype.comp q.inducedStructureEquiv.symm.toElementaryEmbedding
  let N : FOL.Structure Sg := ofMathlib P
  let e (t : Sg.S) : N.carrier t ↪ M.carrier t :=
    (⟨g, g.injective⟩ : ℕ ↪ M.carrier s).trans (sorts t).symm.toEmbedding
  let ρ' (i : Fin k) : N.carrier (Γ i) := q ⟨sorts (Γ i) (ρ i), hmem ⟨i, rfl⟩⟩
  refine ⟨N, e, ρ', fun _ => rfl, ?_, ?_⟩
  · intro i
    change (sorts (Γ i)).symm ((q.symm (q ⟨sorts (Γ i) (ρ i), _⟩) : E).val) = ρ i
    simp
  · intro l Ξ φ v
    have hN := realize_translate N (fun _ => Equiv.refl ℕ) φ v
    have hM := realize_translate M sorts φ (fun i => e (Ξ i) (v i))
    have h := g.map_boundedFormula (translate φ) Empty.elim (v ∘ Fin.rev)
    have hFree : g ∘ (Empty.elim : Empty → ℕ) = Empty.elim := funext fun x => x.elim
    have hBound : (fun i => sorts (Ξ i) (e (Ξ i) (v i))) ∘ Fin.rev = g ∘ (v ∘ Fin.rev) := by
      funext i
      exact (sorts (Ξ i.rev)).apply_symm_apply _
    rw [hFree] at h
    rw [hBound] at hM
    exact hN.symm.trans (h.symm.trans hM)

theorem natModelProperty_of_stablyInfinite [Subsingleton Sg.S] [Countable (language Sg).Symbols]
    {s : Sg.S} {T : Set (FOL.Sentence Sg)} (h : StablyInfinite s T) : NatModelProperty s T := by
  intro k Γ Δ hq hsat
  obtain ⟨M, ρ, hInf, hTheory, hConj⟩ := h Δ hq hsat
  obtain ⟨N, e, ρ', hNat, hVal, hFormula⟩ := normalize s M ρ
  refine ⟨N, ρ', hNat, ?_, ?_⟩
  · intro σ hσ
    have hEmpty : (fun i => e (σ.ctx i) (Fin.elim0 i)) = (fun i => Fin.elim0 i) :=
      funext fun i => i.elim0
    apply (hFormula σ.formula (fun i => i.elim0)).2
    rw [hEmpty]
    exact hTheory σ hσ
  · intro φ hφ
    exact (hFormula φ ρ').2 ((funext hVal).symm ▸ hConj φ hφ)

end Silmaril.Proofs.Logic.Smt.NelsonOppen.StableInfinite
