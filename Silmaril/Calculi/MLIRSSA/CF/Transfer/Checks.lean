module

public import Silmaril.Calculi.MLIRSSA.CF.Transfer.Thms

/-! The same partially terminating graph, with a two-result body,
a Basic CF conditional, or a switch. -/

namespace Silmaril.MLIRSSA.CF.Transfer.Checks

open MLIR.Arith (Env Width)
open MLIR.Pure (i1 Eval)
open MLIR.CF (Edge)
open scoped Silmaril.MLIRSSA.CF.Transfer

private abbrev i2 : Width := ⟨2, by decide⟩
private abbrev D := [[i2], [i2]]
private abbrev a : Interface := ⟨[i2], [i2]⟩

private def selected (x : BitVec 2) := if x = 1 ∨ x = 2 then 1#1 else 0#1

private inductive Op : List Width → Width → Type
  | flag : Op [i2] i1

private def ev : Eval Op
  | _, _, .flag, .cons x .nil => selected x

private def loop : MLIR.CF.Terminator (Label D) [i2] [i2, i2] :=
  .br ⟨.tail .head, .cons .here .nil⟩

private def branch : MLIR.CF.Terminator (Label D) [i2] [i1, i2] :=
  .condBr .here ⟨.head, .cons (.there .here) .nil⟩ ⟨.tail .head, .cons (.there .here) .nil⟩

private def g : Graph Op D [i2] [i2] where
  entry := .letOp .flag (.cons .here .nil) (.terminator branch)
  block
    | .head => .terminator (.ret (.cons .here .nil))
    | .tail .head => .terminator loop
    | .tail (.tail l) => nomatch l

private inductive Body : List Width → List Width → Type
  | classify : Body [i2] [i1, i2]
  | skip {A} : Body A A

private def runBody : ∀ {A K}, Body A K → Env A → Id (Env K)
  | _, _, .classify, .cons x .nil => .cons (selected x) (.cons x .nil)
  | _, _, .skip, xs => xs

private def multi : MLIR.CF.Ordered.Cfg Body (Label D) [i2] [i2] where
  entry := ⟨.classify, branch⟩
  block
    | .head => ⟨.skip, .ret (.cons .here .nil)⟩
    | .tail .head => ⟨.skip, loop⟩
    | .tail (.tail l) => nomatch l

private theorem multi_checked : check (V := Reply D [i2]) (ordered multi runBody) (basic g ev) = true := by decide

example (n : Nat) (x : Env [i2]) : multi.run runBody n x = g.run ev n x :=
  ordered_basic multi runBody g ev ((check_iff (V := Reply D [i2]) _ _).mp multi_checked) n x

private def stop : Edge (Label D) [i2] := ⟨.head, .cons .here .nil⟩
private def spin : Edge (Label D) [i2] := ⟨.tail .head, .cons .here .nil⟩

open MLIR.CF.SwitchAssert (Cfg Outcome)

private def dispatch (correct : Bool) : Cfg Op (Label D) [i2] [i2] :=
  { Cfg.embed g with
    entry := .terminator (.switch {
      flag := .here
      widthSupported := by decide
      defaultEdge := spin
      cases := [(1, stop), (2, if correct then stop else spin), (3, spin)]
      unique := by decide +revert
    }) }

private theorem switch_checked :
    check (switches (dispatch true) ev) (switches (Cfg.embed g) ev) = true := by decide

example : check (switches (dispatch false) ev) (switches (Cfg.embed g) ev) = false := by decide

/-- The return-only validator cannot certify this graph at these budgets. -/
example : Validation.check g ev g ev 3 3 = false := by decide

example (p : Presentation) :
    p.observe (a := a) ⟨ev⟩ (p.compile ⟨D, g⟩) =
      Presentation.encoded (a := a) ev (fun x y => Outcome.returned y ∈ (dispatch true).denotePart ev x) :=
  switch_observe p (a := a) ⟨D, g⟩ ⟨ev⟩ (dispatch true) ev ((check_iff _ _).mp switch_checked)

private def guarded : Cfg Op (Label D) [i2] [i2] :=
  { Cfg.embed g with
    entry := .letOp .flag (.cons .here .nil) (.assert .here "bad flag" (.terminator (.basic branch))) }

/-- Abort cannot be replaced by spinning. -/
example : check (switches guarded ev) (switches (Cfg.embed g) ev) = false := by decide

private def fault (code : Nat) : ∀ {A K}, Body A K → Env A → Except Nat (Env K)
  | _, _, .classify, _ => .error code
  | _, _, .skip, xs => .ok xs

/-- The two bodies have no successful entry result. Their observable errors differ. -/
example : check (ordered multi (fault 1)) (ordered multi (fault 2)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  cases congrArg (fun t => t.entry (.cons 0#2 .nil)) ((check_iff _ _).mp h)

end Silmaril.MLIRSSA.CF.Transfer.Checks
