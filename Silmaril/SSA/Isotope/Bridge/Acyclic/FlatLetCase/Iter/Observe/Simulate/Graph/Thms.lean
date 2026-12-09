module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Graph

/-! # Observed quotients of original cyclic flat graphs

- `graphTm_equiv_iter`: a flat graph whose entry jumps to a block `i` with
  argument `a` compiles, by a native LetIter equation, to the single loop
  `iter (inj i a) body`. Its body is the dispatch loop's body with the entry
  slot removed, which is a syntactic premise
  (`dispatchG … 1 = underBinder body`, checked by computation for concrete
  graphs). The equation is `caseBetaR` through the compiled entry case, then
  `iterBind` backwards.
- `Witness.regionValidity_of_obsQuotient`: two typed flat graphs with the
  same captured context and exits, both entering a block directly, with
  loop-free LetCase starts and bodies for their compiled loops. If the loops
  have an observed common quotient (as in `iter_abortEquiv_of_obsQuotient`),
  then their original `.cfg` regions are valid in the repaired class
  (`RepairedRegionValidity`, through `Witness.regionValidity_iff_iterAbortEquiv`).

The state maps `q`, `q'` and the dispatcher `d` are supplied. They are not
derived from whole-run observations. The premises observe single loop steps
and the mapped start states. Graphs whose entry branches or exits directly
are not covered by `graphTm_equiv_iter`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {blocks exits c : Nat}
  {β : BoundCtx (Ty α) c}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LHasType" => LetCase.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "IHasType" => LetIter.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α))

theorem graphTm_equiv_iter {g : FiniteCFG Φ blocks exits c} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}
    {i : Fin (blocks + exits)} {a : LTm c} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    {body : ITm Empty Φ (c + 1)}
    (hbody : dispatchG (List.ofFn R) (graphCode g R) 1 = ITm.underBinder body)
    (hs : IHasType β (Positional.Iter.inj i.val (Morphism.CaseIter.embed a)) (packedExitType (List.ofFn R)))
    (hb : IHasType (β.snoc (packedExitType (List.ofFn R))) body
      (Silmaril.coprod (packedExitType (List.ofFn D)) (packedExitType (List.ofFn R)))) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R)
      (.iter (Positional.Iter.inj i.val (Morphism.CaseIter.embed a)) body) (packedExitType (List.ofFn D)) :=
  graphTm_equiv_iter_proof hentry hi hbody hs hb

/-- **Original flat graphs, by an observed common quotient.** -/
theorem Witness.regionValidity_of_obsQuotient [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {blocks' : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
    {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α}
    (w : Witness g β R D) (w' : Witness g' β R' D)
    {i : Fin (blocks + exits)} {i' : Fin (blocks' + exits)} {a a' : LTm c}
    (hentry : g.entry = .br i a) (hi : i.val < blocks) (hentry' : g'.entry = .br i' a') (hi' : i'.val < blocks')
    {s s' : LTm c} (hs : Morphism.CaseIter.embed s = Positional.Iter.inj i.val (Morphism.CaseIter.embed a))
    (hs' : Morphism.CaseIter.embed s' = Positional.Iter.inj i'.val (Morphism.CaseIter.embed a'))
    {b b' q q' d : LTm (c + 1)} {X : Ty α}
    (hbody : dispatchG (List.ofFn R) (graphCode g R) 1 = ITm.underBinder (Morphism.CaseIter.embed b))
    (hbody' : dispatchG (List.ofFn R') (graphCode g' R') 1 = ITm.underBinder (Morphism.CaseIter.embed b'))
    (hsT : LHasType β s (packedExitType (List.ofFn R))) (hsT' : LHasType β s' (packedExitType (List.ofFn R')))
    (hbT : LHasType (β.snoc (packedExitType (List.ofFn R))) b
      (.coprod (packedExitType (List.ofFn D)) (packedExitType (List.ofFn R))))
    (hbT' : LHasType (β.snoc (packedExitType (List.ofFn R'))) b'
      (.coprod (packedExitType (List.ofFn D)) (packedExitType (List.ofFn R'))))
    (hq : LHasType (β.snoc (packedExitType (List.ofFn R))) q X)
    (hq' : LHasType (β.snoc (packedExitType (List.ofFn R'))) q' X)
    (hp : LetCase.LocallyNameless.Pure pe q) (hp' : LetCase.LocallyNameless.Pure pe q')
    (hd : LHasType (β.snoc X) d (.coprod (packedExitType (List.ofFn D)) X))
    (sq : ObsRuns pe (β.snoc (packedExitType (List.ofFn R))) (Morphism.CaseIter.embed (stepL b q))
      (Morphism.CaseIter.embed (stepR d q)) (.coprod (packedExitType (List.ofFn D)) X))
    (sq' : ObsRuns pe (β.snoc (packedExitType (List.ofFn R'))) (Morphism.CaseIter.embed (stepL b' q'))
      (Morphism.CaseIter.embed (stepR d q')) (.coprod (packedExitType (List.ofFn D)) X))
    (start : ObsRuns pe β (Morphism.CaseIter.embed (.let₁ s q)) (Morphism.CaseIter.embed (.let₁ s' q')) X) :
    RepairedRegionValidity pe w.typed.erase w'.typed.erase :=
  Witness.regionValidity_of_obsQuotient_proof hpi w w' hentry hi hentry' hi' hs hs' hbody hbody' hsT hsT' hbT hbT'
    hq hq' hp hp' hd sq sq' start

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
