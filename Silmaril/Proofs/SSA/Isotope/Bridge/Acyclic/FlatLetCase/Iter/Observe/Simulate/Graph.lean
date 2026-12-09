module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms

/-! # Proofs: observed quotients of original cyclic flat graphs -/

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

/-- A graph whose entry jumps to a block compiles, natively, to one loop. -/
theorem graphTm_equiv_iter_proof {g : FiniteCFG Φ blocks exits c} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}
    {i : Fin (blocks + exits)} {a : LTm c} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    {body : ITm Empty Φ (c + 1)}
    (hbody : dispatchG (List.ofFn R) (graphCode g R) 1 = ITm.underBinder body)
    (hs : IHasType β (Positional.Iter.inj i.val (Morphism.CaseIter.embed a)) (packedExitType (List.ofFn R)))
    (hb : IHasType (β.snoc (packedExitType (List.ofFn R))) body
      (Silmaril.coprod (packedExitType (List.ofFn D)) (packedExitType (List.ofFn R)))) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R)
      (.iter (Positional.Iter.inj i.val (Morphism.CaseIter.embed a)) body) (packedExitType (List.ofFn D)) := by
  have hflat : flatTm g.entry = .inr (Positional.Iter.inj i.val (Morphism.CaseIter.embed a)) := by
    rw [hentry]
    simp [flatTm, routeTm, hi]
  have hit : IHasType (β.snoc (packedExitType (List.ofFn R))) (.iter (.bv 0) (ITm.underBinder body))
      (packedExitType (List.ofFn D)) :=
    .iter .bv hb.underBinder
  have hg : graphTm g R = .case (.inr (Positional.Iter.inj i.val (Morphism.CaseIter.embed a))) (.bv 0)
      (.iter (.bv 0) (ITm.underBinder body)) := by
    simp only [graphTm, hflat, hbody]
  have hbv : IHasType (β.snoc (packedExitType (List.ofFn D))) (.bv 0) (packedExitType (List.ofFn D)) := .bv
  rw [hg]
  exact (LetIter.LocallyNameless.Equiv.ax (.structural (.caseBetaR _ _ _))
      (.case (.inr hs) hbv hit) (.let₁ hs hit)).trans
    (LetIter.LocallyNameless.Equiv.ax (.iteration (.iterBind _ _)) (.iter hs hb) (.let₁ hs hit)).symm

/-- **Original flat graphs, by an observed common quotient.** -/
theorem Witness.regionValidity_of_obsQuotient_proof [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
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
    RepairedRegionValidity pe w.typed.erase w'.typed.erase := by
  have e₁ := graphTm_equiv_iter_proof (pe := pe) hentry hi hbody (hs ▸ Morphism.CaseIter.embed_hasType hsT)
    (Morphism.CaseIter.embed_hasType hbT)
  have e₂ := graphTm_equiv_iter_proof (pe := pe) hentry' hi' hbody' (hs' ▸ Morphism.CaseIter.embed_hasType hsT')
    (Morphism.CaseIter.embed_hasType hbT')
  rw [← hs] at e₁
  rw [← hs'] at e₂
  have e := iter_abortEquiv_of_obsQuotient hpi hsT hsT' hbT hbT' hq hq' hp hp' hd sq sq' start
  have a₁ : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R)
      (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed b)) (packedExitType (List.ofFn D)) := .equiv e₁
  have a₂ : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g' R')
      (.iter (Morphism.CaseIter.embed s') (Morphism.CaseIter.embed b')) (packedExitType (List.ofFn D)) := .equiv e₂
  have key : RepairedRegionValidity pe w.typed.erase w'.typed.erase ↔ LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (graphTm g R) (graphTm g' R') (packedExitType (List.ofFn D)) :=
    w.regionValidity_iff_iterAbortEquiv pe w' _ _
  have total := a₁.trans (e.trans a₂.symm)
  apply key.mpr
  exact total

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
