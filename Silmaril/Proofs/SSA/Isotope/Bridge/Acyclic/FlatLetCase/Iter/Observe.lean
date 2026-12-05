module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Defs

/-! # Proofs: valid LetIter equations hold in code-valued choice models -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetIter.Semantics.Categorical
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem boundEnv_surjective_iter {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (CVal α Φ) (β := β)) := by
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

theorem irun_eq_of_valid_proof [DecidableEq α]
    (hpure : ∀ f, IsPure pe f → ∃ g : CVal α Φ (instrSrc (τ := Ty α) f) →
      CVal α Φ (instrTrg (τ := Ty α) f), ∀ x, M.eval f x = pure (g x))
    {n : Nat} {β : BoundCtx (Ty α) n} {a b : ITm Empty Φ n} {A : Ty α}
    {da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A} {db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A}
    (h : Syntactic.RepairedLocallySmallValidity pe da db) (ρ : BoundEnv (CVal α Φ) β) :
    irun M da ρ = irun M db ρ := by
  classical
  let := ofInstructionModel (CVal α Φ) M
  have arrows : denoteOfType (CVal α Φ) M da = denoteOfType (CVal α Φ) M db :=
    h (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α Φ))) (ofTypeModel (CVal α Φ))
      (typingCoherent_ofType (ν := Empty) (fun _ : α => LetCase.Structural.Finite.Stop.PureAtom.Code Φ) M)
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun f hf => by
        refine ⟨TypeCat.ofHom (hpure f hf).choose, ?_⟩
        apply Kleisli.hom_ext
        apply ConcreteCategory.coe_ext
        funext x
        change M.eval f x = pure _
        exact (hpure f hf).choose_spec x)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective_iter β ρ
  have ea := denoteOfType_eq (CVal α Φ) M da PUnit.unit packed
  have eb := denoteOfType_eq (CVal α Φ) M db PUnit.unit packed
  rw [arrows] at ea
  have hfree : freeEnv (CVal α Φ) (Γ := (Ctx.nil : Ctx Empty (Ty α))) PUnit.unit = fun x => x.elim := by
    funext x
    exact x.elim
  rw [hfree] at ea eb
  exact ea.symm.trans eb

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
