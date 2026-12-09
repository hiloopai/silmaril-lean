module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate

/-! # Loop equations from observed one-step simulations

This is reflection for loops that need not unfold finitely: their iteration
counts may be unbounded and data dependent. A state relation, presented by
pure maps into a common dispatcher, is checked on raw typed observations of
single loop steps. Contextual pure uniformity (`repaired_uniformity`)
then derives the loop equation.

- `obsRuns_of_mrun`: for loop-free terms, `ObsRuns` follows from equal
  LetCase runs `mrun (choiceModel pe ch)` under every total choice.
- `embed_abortEquiv_of_obsRuns`: loop-free terms with equal raw observations
  are LetIter `AbortEquiv`. This is the reflexive-certificate case of
  `abortEquiv_iff_obsRuns_of_unfold`.
- `iter_abortEquiv_of_obsStep` (observed simulation): take a loop-free body
  `b` over state `A`, a loop-free dispatcher `d` over state `X`, and a pure
  loop-free state map `h : A → X`. If the two sides of the uniformity square,
  one step of `b` then `h` (`stepL b h`) and `h` then one step of `d`
  (`stepR d h`), have equal raw observations, then
  `iter a b ≡ iter (let a h) d` for every start `a`, loops included.
- `iter_abortEquiv_of_obsQuotient` (observed common quotient): two loops
  whose bodies are simulated, along pure maps `q`, `q'`, by one dispatcher
  `d`, and whose start states have equally observed images, are
  `AbortEquiv`.

Assumptions:
- `PureInhabited pe`;
- loop-free LetCase bodies, start terms and state maps;
- pure state maps.

The premises are observational facts about single loop steps and start
states, not equations between the loops. Not covered: pairs of loops that
need no functional state map into a common dispatcher. An example is a loop
polling twice per iteration against one polling once; matching them needs
step regrouping (dinaturality), not uniformity. Equality of whole-loop
observations alone is also not shown to produce such maps.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited Choice ChoiceTotal choiceModel mrun)
open LetIter.LocallyNameless renaming Tm → ITm

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {β : BoundCtx (Ty α) n}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LHasType" => LetCase.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "IHasType" => LetIter.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α))

theorem obsRuns_of_mrun {t u : LTm n} {A : Ty α}
    (dt : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A)
    (du : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β u A)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ, mrun (choiceModel pe ch) dt ρ = mrun (choiceModel pe ch) du ρ) :
    ObsRuns pe β (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A :=
  obsRuns_of_mrun_proof dt du h

theorem embed_abortEquiv_of_obsRuns [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {t u : LTm n} {A : Ty α} (ht : LHasType β t A) (hu : LHasType β u A)
    (h : ObsRuns pe β (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A :=
  embed_abortEquiv_of_obsRuns_proof hpi ht hu h

/-- **Observed simulation.** -/
theorem iter_abortEquiv_of_obsStep [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {a : ITm Empty Φ n} {b h d : LTm (n + 1)} {A X B : Ty α}
    (ha : IHasType β a A) (hb : LHasType (β.snoc A) b (.coprod B A))
    (hh : LHasType (β.snoc A) h X) (hp : LetCase.LocallyNameless.Pure pe h)
    (hd : LHasType (β.snoc X) d (.coprod B X))
    (sq : ObsRuns pe (β.snoc A) (Morphism.CaseIter.embed (stepL b h)) (Morphism.CaseIter.embed (stepR d h))
      (.coprod B X)) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (.iter a (Morphism.CaseIter.embed b))
      (.iter (.let₁ a (Morphism.CaseIter.embed h)) (Morphism.CaseIter.embed d)) B :=
  iter_abortEquiv_of_obsStep_proof hpi ha hb hh hp hd sq

/-- **Observed common quotient.** -/
theorem iter_abortEquiv_of_obsQuotient [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {a a' : LTm n} {b q b' q' d : LTm (n + 1)} {A A' X B : Ty α}
    (ha : LHasType β a A) (ha' : LHasType β a' A')
    (hb : LHasType (β.snoc A) b (.coprod B A)) (hb' : LHasType (β.snoc A') b' (.coprod B A'))
    (hq : LHasType (β.snoc A) q X) (hq' : LHasType (β.snoc A') q' X)
    (hp : LetCase.LocallyNameless.Pure pe q) (hp' : LetCase.LocallyNameless.Pure pe q')
    (hd : LHasType (β.snoc X) d (.coprod B X))
    (sq : ObsRuns pe (β.snoc A) (Morphism.CaseIter.embed (stepL b q)) (Morphism.CaseIter.embed (stepR d q))
      (.coprod B X))
    (sq' : ObsRuns pe (β.snoc A') (Morphism.CaseIter.embed (stepL b' q')) (Morphism.CaseIter.embed (stepR d q'))
      (.coprod B X))
    (start : ObsRuns pe β (Morphism.CaseIter.embed (.let₁ a q)) (Morphism.CaseIter.embed (.let₁ a' q')) X) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B :=
  iter_abortEquiv_of_obsQuotient_proof hpi ha ha' hb hb' hq hq' hp hp' hd sq sq' start

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
