module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.PureBeta.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.UnaryReturn.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Replay.Calls.SumBind.Continuation.Thms

/-! # Proofs: native replay with pure β -/

public section

universe u v w u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent RegionDenotes denoteRegion_spec)
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open Region.Paper (Extension.Eqv)
open Region.Paper.RetainedLet (returnOnce)
open Morphism.CaseSSA (erase erase_hasType erase_pure)
open scoped MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable {α : Type u} {Φ : Type v} [HasTy Φ (Ty α)] {ε : Type w} [HasEff Φ ε] {pe : ε}

theorem erase_instantiate_single' {n : Nat} (a : LetCase.LocallyNameless.Tm Empty Φ n)
    (b : LetCase.LocallyNameless.Tm Empty Φ (n + 1)) :
    erase (b.instantiate a) = (erase b).subst (Tm.singleSubst (erase a)) := by
  rw [Morphism.CaseSSA.erase_instantiate]
  congr 1
  funext i
  cases i <;> rfl

/-- **Native pure let β at the reified LetCase frame**, for every signature:
unary return fusion moves the producer to region level, and the native pure β
seed substitutes it. No branch-value or atom-free restriction. -/
theorem pure_let_beta_proof :
    Positional.Capture.PureLetBetaReplayIn pe (PureReplaySeed (α := α) (Φ := Φ) pe) := by
  intro n β a b A B pure ha hb _
  rw [erase_instantiate_single']
  have hA := erase_hasType ha
  have hB := erase_hasType hb
  have hsub := hB.subst (Tm.Subst.HasType.single hA)
  refine (Positional.Capture.returnOnce_let_split (pe := pe) hA hB).trans ?_
  exact .extra (Region.Paper.UnaryReturn.returnOnce_valueBranches hB |>.hasType |> Region.HasType.let₁ hA)
    (Region.Paper.UnaryReturn.returnOnce_valueBranches hsub).hasType
    (Or.inr (Region.Paper.PureBeta.Step.beta (erase_pure pure) hA
      (Region.Paper.UnaryReturn.returnOnce_valueBranches hB).hasType))

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel (Ty α) V) [InstructionModel J M Φ]
  [RegionTypingCoherent (Φ := Φ) J M]

/-- **Native replay with pure β preserves the denotation** in every coherent
shared-tensor model whose pure instructions are value maps. -/
theorem pureReplay_sound_proof
    (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)
    (hInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Γ : VCtx (Ty α)} {r s : Region Φ} {L : LCtx (Ty α)}
    (h : PureReplayEqv pe Γ r s L) (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    denoteRegion J M hr = denoteRegion J M hs := by
  apply Extension.Eqv.sound J M shared _ h hr hs
  intro _ _ _ _ step p q
  rcases step with (graph | operand) | beta
  · exact Region.Paper.WithBoundEntryEta.seedDenotes J M shared graph p q
  · have eq := SumBind.Continuation.sound J M shared (Extension.Eqv.extra p q operand) p q
    exact ⟨_, denoteRegion_spec J M p, eq.symm ▸ denoteRegion_spec J M q⟩
  · exact Region.Paper.PureBeta.seedDenotes J M hInstr beta p q

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
