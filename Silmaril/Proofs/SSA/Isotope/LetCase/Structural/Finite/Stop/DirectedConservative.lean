module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.DirectedReflect
public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Thms

/-! # Proofs: conservativity of the ordered Elgot class for `lo ⊑ hi` at atomic contexts

The directed trace model lies in the ordered strong Elgot class and satisfies
the directed theory. Its arrows at the packed canonical environment are the
directed runs, so validity gives inclusion of runs, and the readback gives
refinement. -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open CategoryTheory
open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Ordered.Directed (DirSig dirModel dirTheory)
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {α Ψ : Type} [HasTy Ψ (Ty α)] {S T : Ty α}

local notation "Σ'" => DirSig Ψ S T
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs α (DirSig Ψ S T)))
local notation "MT" => ofTypeModel (Val α)

theorem boundEnv_surjective' {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (Val α) (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext (fun i => i.elim0)⟩
  | @snoc _ β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

theorem arrow_apply {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (packed : boundObj MT β) :
    let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
    (denote JT MT (Morphism.CaseIter.derivation d)).of (PUnit.unit, packed) =
      drun d (boundEnv (Val α) packed) := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (Val α) dirModel (Morphism.CaseIter.derivation d)
    PUnit.unit packed).trans ?_
  simp only [Morphism.CaseIter.denote_derivation, drun]
  congr 1
  funext x
  exact x.elim

/-- **Ordered strong Elgot validity of `lo ⊑ hi` reflects into native refinement
at atomic contexts.** -/
theorem refinement_of_valid_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (hv : OrderedLocallySmallValidity false (Ordered.embedTheory (dirTheory (Ψ := Ψ) (S := S) (T := T)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)) :
    Refinement false Γ₀ (Ordered.caseTheory (dirTheory (Ψ := Ψ) (S := S) (T := T))) Δ t u A := by
  classical
  let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
  have hle := hv JT MT (fun X Y => traceHomPreorder X Y) traceLaws
    (typingCoherent_ofType (ν := Empty) (fun _ : α => Nat) dirModel) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ hf => absurd (show (true : Bool) = false from hf) (by decide)) Ordered.Directed.dir_sound
  obtain ⟨packed, hpacked⟩ := boundEnv_surjective' Δ (atomEnv hΔ)
  have hin := hle (PUnit.unit, packed)
  rw [arrow_apply d packed, arrow_apply e packed, hpacked] at hin
  exact refine_atomic hΔ d e hin

/-- Refinement over `lo ⊑ hi` includes directed runs at every environment. -/
theorem drun_le_of_refinement_proof {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : Refinement false Γ₀ (Ordered.caseTheory (dirTheory (Ψ := Ψ) (S := S) (T := T))) β t u A)
    (ρ : BoundEnv (Val α) β) : Tagged.outcomes (drun d ρ) ⊆ Tagged.outcomes (drun e ρ) := by
  classical
  have hv : OrderedLocallySmallValidity false
      (Ordered.embedTheory (dirTheory (Ψ := Ψ) (S := S) (T := T)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
    Ordered.valid_of_refinement false h d e
  let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
  have hle := hv JT MT (fun X Y => traceHomPreorder X Y) traceLaws
    (typingCoherent_ofType (ν := Empty) (fun _ : α => Nat) dirModel) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ hf => absurd (show (true : Bool) = false from hf) (by decide)) Ordered.Directed.dir_sound
  obtain ⟨packed, hpacked⟩ := boundEnv_surjective' β ρ
  have hin := hle (PUnit.unit, packed)
  rw [arrow_apply d packed, arrow_apply e packed, hpacked] at hin
  exact hin

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
