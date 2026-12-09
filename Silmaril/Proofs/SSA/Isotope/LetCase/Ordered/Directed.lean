module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: the directed trace separator -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LetCase.Ordered.DirectedProofs

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Refinement Tm)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open Structural.Finite.Stop (Val Obs Call pendingModel)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open _root_.Silmaril.Isotope.LetCase.Ordered.Directed
open scoped LetSeq.StraightLine.Structural

variable {α Ψ : Type} [HasTy Ψ (Ty α)] {S T : Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "Σ'" => DirSig Ψ S T
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs α (DirSig Ψ S T)))
local notation "MT" => ofTypeModel (Val α)

/-- `lo` has fewer outcomes than `hi`, at every operand. -/
theorem eval_lo_le_hi (x : Val α S) :
    Tagged.outcomes ((dirModel (Ψ := Ψ) (S := S) (T := T)).eval .lo x) ⊆
      Tagged.outcomes ((dirModel (Ψ := Ψ) (S := S) (T := T)).eval .hi x) := by
  intro z hz
  simp only [dirModel, extra, Tagged.outcomes_ofOutcomes, Set.union_empty] at hz
  simp only [dirModel, extra, Tagged.outcomes_ofOutcomes]
  exact Or.inr hz

theorem coherent :
    letI := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
    TypingCoherent (ν := Empty) JT MT Σ' := by
  classical
  exact typingCoherent_ofType (ν := Empty) (fun _ : α => Nat) dirModel

/-- **The directed theory holds in the trace model.** -/
theorem dir_sound :
    letI := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      embedTheory dirTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy := by
  let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
  intro m γ x y B ⟨a, b, ⟨t, ha, hb⟩, hx, hy⟩ dx dy
  subst ha hb hx hy
  have h := dx.toHasType
  change LetIter.LocallyNameless.HasType Σ' Γ₀ γ (.op .lo (Morphism.CaseIter.embed t)) B at h
  cases h with
  | op ht =>
    obtain ⟨dt⟩ := LetIter.LocallyNameless.Derivation.ofHasType ht
    rw [coherent dx (.op dt), coherent dy (.op (f := DirSig.hi) dt)]
    exact traceLaws.comp_mono le_rfl (fun p => eval_lo_le_hi p)

/-- `x : S ⊢ op f x`, at either new primitive's own input type. -/
abbrev dOp (f : Σ') :
    Derivation Σ' Γ₀ (BoundCtx.nil.snoc (instrSrc (τ := Ty α) f)) (.op f (.bv 0)) (instrTrg f) :=
  .op (.bv (ι := 0))

theorem apply_dOp (f : Σ') (x : Val α (instrSrc (τ := Ty α) f)) :
    let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
    (denote JT MT (Morphism.CaseIter.derivation (dOp f))).of (PUnit.unit, (PUnit.unit, x)) =
      dirModel.eval f x := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (Val α) dirModel (Morphism.CaseIter.derivation (dOp f))
    PUnit.unit (PUnit.unit, x)).trans ?_
  simp only [Morphism.CaseIter.denote_derivation]
  exact pure_bind _ _

/-- **The reverse inequality is distinguished**: `hi` may report a pending
`hi` request, which `lo` never does. -/
theorem hi_not_le_lo (x : Val α S) :
    let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
    ¬ denote JT MT (Morphism.CaseIter.derivation (dOp (Ψ := Ψ) (S := S) (T := T) .hi)) ≤
      denote JT MT (Morphism.CaseIter.derivation (dOp (Ψ := Ψ) (S := S) (T := T) .lo)) := by
  intro _ h
  have hsub := h (PUnit.unit, (PUnit.unit, x))
  have ehi := apply_dOp (Ψ := Ψ) (S := S) (T := T) .hi x
  have elo := apply_dOp (Ψ := Ψ) (S := S) (T := T) .lo x
  erw [ehi, elo] at hsub
  have hm : ((Except.error ⟨DirSig.hi, x⟩ : Except (Call α Σ') (Val α T)),
      (1 : LetSeq.StraightLine.Structural.Log α Σ')) ∈
      Tagged.outcomes ((dirModel (Ψ := Ψ) (S := S) (T := T)).eval .hi x) := by
    simp only [dirModel, Tagged.outcomes_ofOutcomes, pendingModel]
    exact Or.inl (Set.mem_insert _ _)
  have hn := hsub hm
  simp only [dirModel, extra, Tagged.outcomes_ofOutcomes, Set.union_empty, pendingModel,
    Set.mem_insert_iff, Set.mem_range] at hn
  rcases hn with h | ⟨y, hy⟩
  · simp at h
  · simp at hy

/-- **The directed theory does not validate its reverse** in the ordered strong
Elgot class: the trace model satisfies `op lo t ⊑ op hi t` and separates. -/
theorem not_valid_reverse (x : Val α S) :
    ¬ OrderedLocallySmallValidity false (embedTheory (dirTheory (Ψ := Ψ) (S := S) (T := T)))
      (Morphism.CaseIter.derivation (dOp (Ψ := Ψ) (S := S) (T := T) .hi))
      (Morphism.CaseIter.derivation (dOp (Ψ := Ψ) (S := S) (T := T) .lo)) := by
  intro hv
  let _ := ofInstructionModel (Val α) (dirModel (Ψ := Ψ) (S := S) (T := T))
  exact hi_not_le_lo x (hv JT MT (fun X Y => traceHomPreorder X Y) traceLaws coherent
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ hf => by cases hf) dir_sound)

/-- Hence native refinement does not derive the reverse inequality. -/
theorem not_refinement_reverse (x : Val α S) :
    ¬ Refinement false Γ₀ (caseTheory (dirTheory (Ψ := Ψ) (S := S) (T := T)))
      (BoundCtx.nil.snoc S) (.op .hi (.bv 0)) (.op .lo (.bv 0)) T :=
  fun h => not_valid_reverse x (valid_of_refinement false h _ _)

end Silmaril.Isotope.LetCase.Ordered.DirectedProofs
