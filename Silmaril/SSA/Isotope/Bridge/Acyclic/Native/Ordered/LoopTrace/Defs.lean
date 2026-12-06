module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Loop.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.TestModel.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Defs

/-! # Finite step traces of one loop header in the trace models

`LoopRuns step a e w` (any `Tagged W T`): a **finite** run of the one-step
function `step : A → Tagged W T (B ⊕ A)` from the state `a`, with result `e`
and accumulated log `w` (concatenated in execution order):
- `exit`: the step returns an outward value `b`;
- `pend`: the step ends in an incomplete observation `error t` (a pending
  request), with its log;
- `back`: the step returns a new state `a'` with log `u`, and a finite run
  continues from `a'` with log `v`; the run's log is `u * v`.

A state from which every step returns to the back edge has **no** finite
run. Divergence is the absence of a finite run, not an extra outcome.

For the canonical trace model of `TSig` (the Kleisli category of
`CObs α Σ'`, code values `CVal α Σ'`, any instruction model), `kof f` reads
a Kleisli arrow as a monadic function. `packetStep hp ρ v` runs the loop
body at the unchanged ambient environment `ρ` and the header packet `v`, and
classifies its label: an outward exit (`inl`, the original exit tag and
payload) or the back edge (`inr`, the next packet).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Silmaril.Semantics.NondeterministicTrace
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (TypeModel InstructionModel ofTypeModel)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

universe u

/-- **Finite runs of a loop step function.** -/
inductive LoopRuns {W T A B : Type u} [Monoid W] (step : A → Tagged W T (B ⊕ A)) :
    A → Except T B → W → Prop
  | exit {a : A} {b : B} {w : W} : (.ok (.inl b), w) ∈ Tagged.outcomes (step a) → LoopRuns step a (.ok b) w
  | pend {a : A} {t : T} {w : W} : (.error t, w) ∈ Tagged.outcomes (step a) → LoopRuns step a (.error t) w
  | back {a a' : A} {e : Except T B} {u v : W} :
      (.ok (.inr a'), u) ∈ Tagged.outcomes (step a) → LoopRuns step a' e v → LoopRuns step a e (u * v)

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

/-- A Kleisli arrow of the trace model as a monadic function. -/
abbrev kof {X Y : Type}
    (f : (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))).obj X ⟶
      (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))).obj Y) :
    X → CObs α (TSig G gsrc gtrg K P src trg a₀) Y :=
  f.of

/-- Classify a body label at `A :: L`: an outward exit or the next packet. -/
noncomputable def loopClassify {A : Ty α} {L : LCtx (Ty α)}
    (t : labelObj (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) (A :: L)) :
    labelObj (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) L ⊕ CVal α (TSig G gsrc gtrg K P src trg a₀) A :=
  match (Types.binaryCoproductIso _ _).hom
      (labelAppendSplit (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) [A] L t) with
  | .inl e => .inl e
  | .inr x => .inr (singletonLabelPayload (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) A x)

/-- One loop step at the ambient environment `ρ` and header packet `v`. -/
noncomputable def packetStep
    [InstructionModel (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀))))
      (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) (TSig G gsrc gtrg K P src trg a₀)]
    {Γ : VCtx (Ty α)} {A : Ty α} {L : LCtx (Ty α)} {p : Region (TSig G gsrc gtrg K P src trg a₀)}
    (hp : Region.HasType (A :: Γ) p (A :: L))
    (ρ : ctxObj (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) Γ)
    (v : CVal α (TSig G gsrc gtrg K P src trg a₀) A) :
    CObs α (TSig G gsrc gtrg K P src trg a₀)
      (labelObj (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) L ⊕ CVal α (TSig G gsrc gtrg K P src trg a₀) A) :=
  kof (denoteRegion (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀))))
      (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) hp) (ρ, v) >>= fun t => pure (loopClassify t)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
