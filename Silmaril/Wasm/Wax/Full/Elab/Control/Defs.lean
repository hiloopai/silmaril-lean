module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

@[expose] public section

/-! # The control lane

`type_block_construct` and `type_branch` of `src/lib-wax/typing.ml`
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). This lane covers `do` blocks,
`loop`, `if`, `while`, `br`, `br_if` to a label without values, `return`,
`unreachable` and `?:`.

* Omitted block results are inferred by joining the reachable fall-through with the
  values of branches to the label.
* After a branch, `return` or `unreachable` the stack is polymorphic, and the
  end-of-block check is skipped.
* Block parameters and `br_if` with values need stack holes, and are reported.
* `br_table`, `dispatch` and `match` are declined; they are still open.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Control

open Elab

/-- A `do` block or `loop`: declared results are checked; omitted ones are inferred by
joining the reachable fall-through and the branches to a block's label. A branch to a
loop's label continues the loop and carries no values. -/
def elabBlock (h : Hooks) (l : Option Label) (typ : FuncType) (isLoop : Bool) (body : List (Instr Loc)) :
    ElabM (List TypedInstr × Array Cell) := do
  unless typ.params.isEmpty do fail (l.map (·.loc) |>.getD ⟨0, 0⟩) "block parameters need stack holes (locals lane)"
  let loc := (l.map (·.loc)).getD ⟨0, 0⟩
  let declared ← typ.results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  let targets : Option (Array Cell) :=
    if isLoop then some #[] else if declared.isEmpty then none else some declared.toArray
  modify fun s => { s with labels := ⟨l.map (·.desc), targets, [], false⟩ :: s.labels }
  let (body', stack, reach) ← h.elabSeq body
  let info ← match (← get).labels with
    | i :: _ => pure i
    | [] => fail loc "label stack underflow"
  -- After a block: its end is reached by falling through or by a branch to its label.
  -- After a loop: only by falling through (a branch to a loop's label continues it).
  let reachOut := reach || (!isLoop && info.taken)
  modify fun s => { s with labels := s.labels.tail, reachable := reachOut }
  if declared.isEmpty then
    let exits := (if reach then [stack] else []) ++ (if isLoop then [] else info.collected)
    return (body', ← joinExits h loc exits)
  else
    if reach then checkValues h loc stack declared.toArray
    return (body', declared.toArray)


def elabLane (h : Hooks) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  let loc := i.info
  let mk (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr := .mk d (annot cells loc) i.hints
  match i.desc with
  | .unreachable => do markUnreachable; return some <| mk .unreachable #[]
  | .return_ v => do
    let v' ← v.mapM h.elabInstr
    let vals := (v'.map (·.info.cells)).getD #[]
    checkValues h loc vals (← get).returns
    markUnreachable
    return some <| mk (.return_ v') #[]
  | .br l v => do
    let v' ← v.mapM h.elabInstr
    deliver h loc l ((v'.map (·.info.cells)).getD #[])
    markUnreachable
    return some <| mk (.br l v') #[]
  | .brIf l c => do
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    deliver h loc l #[]
    return some <| mk (.brIf l c') #[]
  | .select c a b => do
    let a' ← h.elabInstr a
    let b' ← h.elabInstr b
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    let ca ← one a'
    let r ← joinCells h loc ca (← one b')
    return some <| mk (.select c' a' b') #[r]
  | .block l typ body => do
    let (body', res) ← elabBlock h l typ false body.desc
    return some <| mk (.block l typ ⟨body', body.loc⟩) res
  | .loop l typ body => do
    let (body', res) ← elabBlock h l typ true body.desc
    return some <| mk (.loop l typ ⟨body', body.loc⟩) res
  | .if_ l typ c t e => do
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    unless typ.params.isEmpty do fail loc "block parameters need stack holes (locals lane)"
    let declared ← typ.results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
    let info : LabelInfo := ⟨l.map (·.desc), if declared.isEmpty then none else some declared.toArray, [], false⟩
    let saved ← get
    modify fun s => { s with labels := info :: s.labels }
    let (t', st, rt) ← h.elabSeq t.desc
    modify fun s => { s with reachable := true }
    let (e', se, re) ← match e with
      | some e => do let (x, y, z) ← h.elabSeq e.desc; pure (some ⟨x, e.loc⟩, y, z)
      | none => pure (none, #[], true)
    let info ← match (← get).labels with
      | i :: _ => pure i
      | [] => fail loc "label stack underflow"
    modify fun s => { s with labels := s.labels.tail, locals := saved.locals, reachable := rt || re || info.taken }
    let res ← if declared.isEmpty then do
        let exits := (if rt then [st] else []) ++ (if re then [se] else []) ++ info.collected
        joinExits h loc exits
      else do
        if rt then checkValues h loc st declared.toArray
        if re then checkValues h loc se declared.toArray
        pure declared.toArray
    return some <| mk (.if_ l typ c' ⟨t', t.loc⟩ e') res
  | .while_ l c step body => do
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    let saved ← get
    modify fun s => { s with labels := ⟨l.map (·.desc), some #[], [], false⟩ :: s.labels }
    let (b', sb, rb) ← h.elabSeq body.desc
    if rb && !sb.isEmpty then fail loc "a `while` body leaves values"
    let step' ← step.mapM h.elabInstr
    modify fun s => { s with labels := s.labels.tail, locals := saved.locals, reachable := true }
    return some <| mk (.while_ l c' step' ⟨b', body.loc⟩) #[]
  | _ => return none

def lane : ElabLane := { name := "control", run := elabLane }

end Silmaril.Wasm.Wax.Full.Elab.Control
