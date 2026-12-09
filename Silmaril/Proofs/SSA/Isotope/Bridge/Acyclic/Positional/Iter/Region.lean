module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Region.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms

/-! # Proofs: the original λSSA table region and its LetIter loop -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical
  (Denotes RegionDenotes RegionTypingCoherent denoteRegion labelInject unpackLabel ctxObj)
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj)
open Iter

universe u v w h k w'

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

namespace Iter

theorem denote_embedD {ν : Type w'} [DecidableEq ν] {Γ : Isotope.Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {t : LetCase.LocallyNameless.Tm ν Φ n} {A : τ} (d : LetCase.LocallyNameless.Derivation Φ Γ β t A) :
    LetIter.Semantics.Categorical.denote J M (embedD d) = LetCase.Semantics.Categorical.denote J M d := by
  induction d with
  | fv h => rfl
  | bv => rfl
  | op h ih => exact congrArg (· ≫ _) ih
  | let₁ h k ih ik =>
    exact congrArg₂ (fun x y => LetIter.ProofRelevant.Semantics.Categorical.bind J x (J.map _ ≫ y)) ih ik
  | unit => rfl
  | pair h k ih ik =>
    exact congrArg (· ≫ _) (congrArg₂ (LetIter.ProofRelevant.Semantics.Categorical.pair J) ih ik)
  | let₂ h k ih ik =>
    exact congrArg₂ (fun x y => LetIter.ProofRelevant.Semantics.Categorical.bind J x
      (J.map _ ≫ J.map _ ≫ y)) ih ik
  | inl h ih => exact congrArg (· ≫ _) ih
  | inr h ih => exact congrArg (· ≫ _) ih
  | case h l r ih il ir =>
    change LetIter.ProofRelevant.Semantics.Categorical.caseWithContext J
      (LetIter.Semantics.Categorical.denote J M (embedD h) ≫ _)
      (J.map _ ≫ LetIter.Semantics.Categorical.denote J M (embedD l))
      (J.map _ ≫ LetIter.Semantics.Categorical.denote J M (embedD r)) = _
    rw [ih, il, ir]
    rfl
  | abort h ih => exact congrArg (· ≫ _) ih

end Iter

/-- Under region coherence, a term has at most one structural denotation:
compare the two singleton jumps and drop the singleton label. -/
theorem denotes_unique [RegionTypingCoherent (Φ := Φ) J M] {Γ : VCtx τ} {t : Tm Φ} {A : τ}
    {ht : Tm.HasType Γ t A} {f g : J.obj (ctxObj M Γ) ⟶ J.obj (M.obj A)}
    (df : Denotes J M ht f) (dg : Denotes J M ht g) : f = g := by
  have e := RegionTypingCoherent.denotes_eq (RegionDenotes.br (h := (rfl : At [A] 0 A)) df)
    (RegionDenotes.br (h := (rfl : At [A] 0 A)) dg)
  have e' := congrArg (· ≫ J.map (LambdaSSA.Semantics.Categorical.singletonLabelPayload M A)) e
  simpa only [Category.assoc, ← J.map_comp, LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelInject_payload, J.map_id,
    Category.comp_id] using e'

variable {L : LCtx τ} {n : Nat}

theorem Table.toSSA_denote_iter_proof [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M]
    (p : Table Φ L n) (i : Fin n) {d : Nat} {β : BoundCtx τ d} (a : Operand Φ β (p.types i))
    (shared : ∃ e : J.obj (envObj M (Ctx.nil : Ctx Empty τ) β) ⊗
          J.obj (M.obj (packedExitType (List.ofFn p.types))) =
        J.obj (envObj M (Ctx.nil : Ctx Empty τ) β ⊗ M.obj (packedExitType (List.ofFn p.types))),
      Functor.StrongPremonoidal.tensorIso (J := J) _ _ = eqToIso e) :
    denoteRegion J M (p.toSSA_hasType i a) =
      J.map (contextMap M β) ≫ LetIter.Semantics.Categorical.denote J M (p.iterD i (embedD a.2)) ≫
        J.map (unpackLabel M L) := by
  rw [p.iter_denote_unpack J M i (embedD a.2) shared, denote_embedD, p.toSSA_denote J M i a,
    ← Category.assoc]
  congr 1
  exact denotes_unique J M (LambdaSSA.Semantics.Categorical.denote_spec J M _) (operandDenotes J M a.2)

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional
