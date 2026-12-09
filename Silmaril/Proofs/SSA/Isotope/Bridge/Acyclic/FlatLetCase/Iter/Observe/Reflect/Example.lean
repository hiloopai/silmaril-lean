module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms

/-! # Proofs: examples for the converse of cyclic observational soundness -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ReflectExample

open CategoryTheory
open LetCase.Structural.Finite.Stop.PureAtom (CObs Choice ChoiceTotal ProdTy Code)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Syntactic (abortEquiv_iff_repairedLocallySmallValidity)

theorem vac_no_total_proof (ch : Choice Unit VOp) : ¬ ChoiceTotal false ch := fun h => by
  obtain ⟨v, -⟩ := h VOp.f rfl (fun h => h) Code.unit
  exact (show PEmpty from v).elim

/-- `inl ()`, typed. -/
abbrev inlD : IDer VOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (.inl .unit) (.coprod .unit .unit) :=
  .inl .unit

/-- `inr ()`, typed. -/
abbrev inrD : IDer VOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (.inr .unit) (.coprod .unit .unit) :=
  .inr .unit

/-- Empty atoms: the only pure primitive is the empty function. -/
def emptyAtoms : Isotope.Semantics.InstructionModel (Ty.denote (fun _ : Unit => PEmpty)) VOp (CObs Unit VOp) :=
  ⟨fun _ x => (show PEmpty from x).elim⟩

theorem vac_not_abortEquiv_proof :
    ¬ LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (.inl .unit : ITm Empty VOp 0) (.inr .unit) (.coprod .unit .unit) := by
  intro h
  have hv : LetIter.Semantics.Categorical.Syntactic.RepairedLocallySmallValidity (false : Bool) inlD inrD :=
    (abortEquiv_iff_repairedLocallySmallValidity (false : Bool) inlD inrD).mp h
  classical
  let := ofInstructionModel (Ty.denote (fun _ : Unit => PEmpty)) emptyAtoms
  have arrows : denoteOfType (Ty.denote (fun _ : Unit => PEmpty)) emptyAtoms inlD =
      denoteOfType (Ty.denote (fun _ : Unit => PEmpty)) emptyAtoms inrD :=
    hv (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs Unit VOp))) (ofTypeModel (Ty.denote (fun _ : Unit => PEmpty)))
      (typingCoherent_ofType (ν := Empty) (fun _ : Unit => PEmpty) emptyAtoms)
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ => by
        refine ⟨TypeCat.ofHom (fun x => x), ?_⟩
        apply Kleisli.hom_ext
        apply ConcreteCategory.coe_ext
        funext x
        exact (show PEmpty from x).elim)
  have ea := denoteOfType_eq (Ty.denote (fun _ : Unit => PEmpty)) emptyAtoms inlD PUnit.unit PUnit.unit
  have eb := denoteOfType_eq (Ty.denote (fun _ : Unit => PEmpty)) emptyAtoms inrD PUnit.unit PUnit.unit
  rw [arrows] at ea
  have e := ea.symm.trans eb
  simp only [LetIter.LocallyNameless.Derivation.denote, pure_bind] at e
  have e' : (pure (Sum.inl PUnit.unit) : CObs Unit VOp (PUnit ⊕ PUnit)) = pure (Sum.inr PUnit.unit) := e
  have h₁ : ((Except.ok (Sum.inl PUnit.unit), 1) : Except (LetCase.Structural.Finite.Stop.PureAtom.CCall Unit VOp)
      (PUnit ⊕ PUnit) × FreeMonoid (LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit VOp)) ∈
      Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes
        (pure (Sum.inl PUnit.unit) : CObs Unit VOp (PUnit ⊕ PUnit)) := rfl
  rw [e'] at h₁
  have h₂ : ((Except.ok (Sum.inl PUnit.unit), 1) : Except (LetCase.Structural.Finite.Stop.PureAtom.CCall Unit VOp)
      (PUnit ⊕ PUnit) × FreeMonoid (LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit VOp)) =
      (Except.ok (Sum.inr PUnit.unit), 1) := h₁
  simp at h₂

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ReflectExample
