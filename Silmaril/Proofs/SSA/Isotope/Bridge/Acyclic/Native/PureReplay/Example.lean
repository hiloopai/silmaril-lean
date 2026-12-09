module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Thms

/-! # Proofs: native derivations that share a generator result and prune a repeated test

Every step is a native λSSA rewrite: pure β (`PureReplayEqv.beta`), and the
Paper native rules `caseValue`, `caseInl`, `caseInr` and `letValue` under the
typed contextual closure. No LetCase equation is replayed.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureReplayExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (g s)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff)
open Region.Paper (Extension.Eqv)

set_option backward.isDefEq.respectTransparency false

/-- Close a concrete typing goal by its syntax-directed constructors. -/
local macro "tyck" : tactic => `(tactic| repeat (first | rfl | exact Ty.unit | constructor))

/-- One native pure β step substitutes the bound generator result `g(a)`
into the request continuation. -/
theorem share_replay_proof (m : Lv) :
    PureReplayEqv TEff.pure Δa.toList ((shareLet m).guardedSSA 0) ((shareRecompute m).guardedSSA 0)
      [.product N N] := by
  have h1 := ((shareLet m).toSSA_hasType (L := [.product N N]) (exit := 0) rfl).bindBranchArguments.hasType
  have h2 :=
    ((shareRecompute m).toSSA_hasType (L := [.product N N]) (exit := 0) rfl).bindBranchArguments.hasType
  change Region.HasType _ (.let₁ _ _) _ at h1
  cases h1 with
  | let₁ ha hb => exact PureReplayEqv.beta (.op rfl .var) ha hb h2

/-- The test type. -/
private abbrev Bo : Ty Unit := .coprod .unit .unit

/-- `test(g(x))`. -/
private abbrev tst (x : Tm Sig) : Tm Sig := .op TSig.test (.op g x)

/-- The guarded return of a variable. -/
private abbrev ret (i : Nat) : Region Sig := .let₁ (.var i) (.br 0 (.var 0))

/-- `pruneTwice` with the test result named (variable `0`, used by both tests). -/
private abbrev named (m : Lv) : Region Sig :=
  .case (.var 0) (.let₁ (.op (s m) (.var 2)) (.case (.var 2) (ret 1) (ret 4))) (ret 2)

/-- `named` with both tests on a fresh copy of the result: the case-extensionality
motive. -/
private abbrev motive (m : Lv) : Region Sig :=
  .case (.var 0) (.let₁ (.op (s m) (.var 3)) (.case (.var 2) (ret 1) (ret 5))) (ret 3)

/-- The pruned left arm. -/
private abbrev armL (m : Lv) : Region Sig := .let₁ (.op (s m) (.var 2)) (ret 0)

/-- **Pruning a repeated test across a request, natively.** Pure β names the
test result `t = test(g(a))` (backwards); case extensionality (`caseValue`)
on `t` makes both tests inspect the same injection in each arm; `caseInl` /
`caseInr` and `letValue` select the branches (the second test, after the
request, selects `inl`); pure β substitutes `t` back. -/
theorem prune_replay_proof (m : Lv) :
    PureReplayEqv TEff.pure Δa.toList ((pruneTwice m).guardedSSA 0) ((pruneOnce m).guardedSSA 0) [N] := by
  have hP1 := ((pruneTwice m).toSSA_hasType (L := [N]) (exit := 0) rfl).bindBranchArguments.hasType
  have hP2 := ((pruneOnce m).toSSA_hasType (L := [N]) (exit := 0) rfl).bindBranchArguments.hasType
  have ht : Tm.HasType [N] (tst (.var 0)) Bo := by tyck
  have hp : Tm.Pure TEff.pure (tst (.var 0)) := .op rfl (.op rfl .var)
  have name : PureReplayEqv TEff.pure [N] (.let₁ (tst (.var 0)) (named m)) ((pruneTwice m).guardedSSA 0)
      [N] :=
    PureReplayEqv.beta hp ht (by tyck) hP1
  have unname : PureReplayEqv TEff.pure [N] (.let₁ (tst (.var 0)) (.case (.var 0) (armL m) (ret 2)))
      ((pruneOnce m).guardedSSA 0) [N] :=
    PureReplayEqv.beta hp ht (by tyck) hP2
  have hmotive : Region.HasType [Bo, Bo, N] (motive m) [N] := by tyck
  have ext : PureReplayEqv TEff.pure [Bo, N]
      (.case (.var 0) ((motive m).substVars (Tm.replaceNewest (.inl (.var 0))))
        ((motive m).substVars (Tm.replaceNewest (.inr (.var 0))))) (named m) [N] :=
    Extension.Eqv.paper (.cfgEta (.native (.caseValue (.var rfl) hmotive)))
  -- left arm: the first test selected `inl`, so does the second one
  have l1 : PureReplayEqv TEff.pure [.unit, Bo, N]
      ((motive m).substVars (Tm.replaceNewest (.inl (.var 0))))
      (.let₁ (.var 0) (.let₁ (.op (s m) (.var 3)) (.case (.inl (.var 2)) (ret 1) (ret 5)))) [N] :=
    Extension.Eqv.paper (.cfgEta (.native (.base (.caseInl (B := Ty.unit) (by tyck) (by tyck) (by tyck)))))
  have l2 : PureReplayEqv TEff.pure [.unit, Bo, N]
      (.let₁ (.var 0) (.let₁ (.op (s m) (.var 3)) (.case (.inl (.var 2)) (ret 1) (ret 5))))
      (.let₁ (.op (s m) (.var 2)) (.case (.inl (.var 1)) (ret 1) (ret 4))) [N] :=
    Extension.Eqv.paper (.cfgEta (.native (.letValue (.var rfl) (by tyck))))
  have l3 : PureReplayEqv TEff.pure [N, .unit, Bo, N]
      (.case (.inl (.var 1)) (ret 1) (ret 4)) (.let₁ (.var 1) (ret 1)) [N] :=
    Extension.Eqv.paper (.cfgEta (.native (.base (.caseInl (B := Ty.unit) (by tyck) (by tyck) (by tyck)))))
  have l4 : PureReplayEqv TEff.pure [N, .unit, Bo, N] (.let₁ (.var 1) (ret 1)) (ret 0) [N] :=
    Extension.Eqv.paper (.cfgEta (.native (.letValue (.var rfl) (by tyck))))
  -- right arm: the first test selected `inr`
  have r1 : PureReplayEqv TEff.pure [.unit, Bo, N]
      ((motive m).substVars (Tm.replaceNewest (.inr (.var 0)))) (.let₁ (.var 0) (ret 3)) [N] :=
    Extension.Eqv.paper (.cfgEta (.native (.base (.caseInr (A := Ty.unit) (by tyck) (by tyck) (by tyck)))))
  have r2 : PureReplayEqv TEff.pure [.unit, Bo, N] (.let₁ (.var 0) (ret 3)) (ret 2) [N] :=
    Extension.Eqv.paper (.cfgEta (.native (.letValue (.var rfl) (by tyck))))
  have arms : PureReplayEqv TEff.pure [Bo, N]
      (.case (.var 0) ((motive m).substVars (Tm.replaceNewest (.inl (.var 0))))
        ((motive m).substVars (Tm.replaceNewest (.inr (.var 0))))) (.case (.var 0) (armL m) (ret 2)) [N] :=
    Extension.Eqv.case (by tyck) (l1.trans (l2.trans (Extension.Eqv.let₁ (by tyck) (l3.trans l4))))
      (r1.trans r2)
  exact name.symm.trans ((Extension.Eqv.let₁ ht (ext.symm.trans arms)).trans unname)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureReplayExample
