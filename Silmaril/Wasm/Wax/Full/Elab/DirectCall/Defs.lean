module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

@[expose] public section

/-! # Interim: direct calls

A minimal direct-call lane, so that the module vertical slice can call functions until
the calls lane (#7746) is wired. It is retired at that point: the registry swaps it for
the calls lane, which owns direct, tail, indirect and reference calls, paths and call
hints.

It covers `f(args)` and `become f(args)` for a declared function `f`, typed against
`f`'s signature; a tail call is also checked against the caller's results. Anything
else is declined.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.DirectCall

open Elab

def elabCall (h : Hooks) (tail : Bool) (f : Instr Loc) (args : List (Instr Loc)) : ElabM (Option TypedInstr) := do
  let loc := f.info
  let wrap (f' : TypedInstr) (args' : List TypedInstr) (cells : Array Cell) : TypedInstr :=
    .mk (if tail then .tailCall f' args' else .call f' args') ⟨cells, loc⟩ {}
  match f.desc with
  | .get x =>
    match ← resolveVariable x with
    | .func sig => do
      let args' ← args.mapM h.elabInstr
      let vals := args'.foldl (fun acc a => acc ++ a.info.cells) #[]
      let ps ← sig.params.mapM fun p => do fresh (.valtype (← resolveValType loc p))
      checkValues h loc vals ps.toArray
      let rs ← sig.results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
      if tail then
        checkValues h loc rs.toArray (← get).returns
        markUnreachable
      let f' : TypedInstr := .mk (.get x) ⟨#[], x.loc⟩ {}
      return some (wrap f' args' (if tail then #[] else rs.toArray))
    | _ => return none
  | _ => return none

def elabLane (h : Hooks) (i : Instr Loc) : ElabM (Option TypedInstr) :=
  match i.desc with
  | .call f args => elabCall h false f args
  | .tailCall f args => elabCall h true f args
  | _ => pure none

def lane : ElabLane := { name := "direct calls (interim)", run := elabLane }

end Silmaril.Wasm.Wax.Full.Elab.DirectCall
