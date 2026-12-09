module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.PureReplay

/-! # Native replay with pure β: the pure let-β obligation, discharged

**Why the existing replay needs a branch value.** `ReplaySeed`'s let β is
native value β (`Paper` `cfgEta`/`letValue`). The existing discharge of the
pure obligation (`PureLetBetaReplay.of_noPureInstructions`) normalizes a pure
term to a value under closing constructor substitutions. That needs every
input type to have constructor values (atom-free, `α = Empty`) and no pure
instructions: a pure generator call or a test is never an SSA value, and an
atom slot has no constructor value to close with.

**Native pure β.** `PureReplayEqv pe` adds the narrowly typed native seed
`PureBeta.Step pe` (`let x = a in r ⟶ r[a/x]` for a typed `Tm.Pure pe`
operand, any region body). Then:
- `pure_let_beta`: the root obligation `PureLetBetaReplayIn` holds in
  `PureReplayEqv` **for every signature and purity test**: unary return
  fusion (`returnOnce_let_split`) moves the producer to region level, and one
  pure β step substitutes it;
- `reify_equiv_pure`: every LetCase equation (`Equiv pe`) replays natively
  between the guarded reifications, with no extra hypothesis;
- `PureReplayEqv.sound`: in every coherent shared-tensor model whose
  pure-annotated instructions are value maps, native replay with pure β
  preserves the region denotation (pure β: `PureBeta.seedDenotes`, by
  `Tm.Pure.denotes_map` and `RegionDenotes.substValue`; the replay seed: its
  existing seed denotations). No compiled equivalence or validity is used.
-/

public section

universe u v w u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent)
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetCase.LocallyNameless (Derivation Equiv)
open scoped MonoidalCategory

variable {α : Type u} {Φ : Type v} [HasTy Φ (Ty α)] {ε : Type w} [HasEff Φ ε] {pe : ε}

/-- **The pure let-β obligation holds natively with pure β**, for every
signature. -/
theorem pure_let_beta : Positional.Capture.PureLetBetaReplayIn pe (PureReplaySeed (α := α) (Φ := Φ) pe) :=
  pure_let_beta_proof

/-- **LetCase equations replay natively** with pure β, unconditionally. -/
theorem reify_equiv_pure {d : Nat} {β : BoundCtx (Ty α) d} {a b : LetCase.LocallyNameless.Tm Empty Φ d}
    {A : Ty α} (da : Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a A)
    (db : Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β b A)
    (eq : Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β a b A) :
    PureReplayEqv pe β.toList ((Code.ofLetCase da).guardedSSA 0) ((Code.ofLetCase db).guardedSSA 0) [A] :=
  Positional.Capture.reify_equiv_in pure_let_beta da db eq

/-- Native replay embeds. -/
theorem PureReplayEqv.of_replay {Γ : VCtx (Ty α)} {r s : Region Φ} {L : LCtx (Ty α)}
    (h : Positional.Capture.ReplayEqv pe Γ r s L) : PureReplayEqv pe Γ r s L :=
  h.mapSeed Or.inl

/-- One native pure β step. -/
theorem PureReplayEqv.beta {Γ : VCtx (Ty α)} {L : LCtx (Ty α)} {a : Tm Φ} {A : Ty α} {body : Region Φ}
    (hp : Tm.Pure pe a) (ha : Tm.HasType Γ a A) (hb : Region.HasType (A :: Γ) body L)
    (hs : Region.HasType Γ (body.substVars (Tm.singleSubst a)) L) :
    PureReplayEqv pe Γ (.let₁ a body) (body.substVars (Tm.singleSubst a)) L :=
  .extra (.let₁ ha hb) hs (Or.inr (.beta hp ha hb))

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel (Ty α) V) [InstructionModel J M Φ]
  [RegionTypingCoherent (Φ := Φ) J M]

/-- **Native replay with pure β is sound** where pure instructions are value
maps. -/
theorem PureReplayEqv.sound
    (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)
    (hInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Γ : VCtx (Ty α)} {r s : Region Φ} {L : LCtx (Ty α)}
    (h : PureReplayEqv pe Γ r s L) (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    denoteRegion J M hr = denoteRegion J M hs :=
  pureReplay_sound_proof J M shared hInstr h hr hs

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
