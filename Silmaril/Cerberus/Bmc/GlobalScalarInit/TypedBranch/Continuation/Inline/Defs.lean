module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline

open Core CoreAdapter

abbrev Saved := List Sym × Body

/-- Source procedure lookup, before substitution. An outer `none` means
exhaustion or unsupported syntax, `some none` means no label. A sequence
whose left child matches keeps its right continuation, as in the pin. -/
def findLabel (label : Sym) : Nat → Body → Option (Option Saved)
  | 0, _ => none
  | n+1, .mk ann e => do
    match e with
    | .save (name, _) vars body =>
      if name.key = label.key then return some (vars.map Prod.fst,body)
      else findLabel label n body
    | .sseq pat l r | .wseq pat l r =>
      match ← findLabel label n l with
      | none => findLabel label n r
      | some (formals,body) =>
        let node := match e with | .sseq .. => ExprNode.sseq pat body r | _ => .wseq pat body r
        return some (formals,.mk ann node)
    | .if_ _ l r =>
      match ← findLabel label n l with
      | some found => return some found
      | none => findLabel label n r
    | .case_ _ arms =>
      let found ← arms.mapM (fun (_, b) => findLabel label n b)
      return found.findSome? id
    | .let_ _ _ b => findLabel label n b
    | .pure _ | .action _ | .bound _ | .run .. | .nd _ | .unseq _ => return none
    | _ => none

/-- Paths to the two administrative occurrences use only sequence children.
The lookup is on the input syntax, never on the expanded virtual child. -/
def seqAt : Path → Body → Option Body
  | [], e => some e
  | i :: is, .mk _ (.sseq _ l r) | i :: is, .mk _ (.wseq _ l r) =>
    if i = 0 then seqAt is l else if i = 1 then seqAt is r else none
  | _, _ => none

/-- Binder-free clause of `unsafe_substitute_expr`: replace the node of the
returned symbol, retaining the occurrence's annotations and type. A free
returned symbol is outside the admitted terminal fragment. -/
def substitute (args : List (Sym × TypedProfile.Pure)) : Body → Option Body
  | .mk ann (.pure (.mk pann ty (.sym s))) => do
    let .mk _ _ value := (← (args.map fun (k,v) => (k.key,v)).lookup s.key)
    return .mk ann (.pure (.mk pann ty value))
  | _ => none

def bindArguments (formals : List Sym) (args : List TypedProfile.Pure) : Option (List (Sym × TypedProfile.Pure)) :=
  if formals.length = args.length ∧ (formals.map Sym.key).Nodup then some (formals.zip args) else none

structure Entries where
  runUid : Nat
  saveUid : Nat
  run : Body
  save : Body

def Entries.lookup (x : Entries) (i : Nat) : Option Body :=
  if i = x.runUid then some x.run else if i = x.saveUid then some x.save else none

def Entries.install (x : Entries) (s : Scope) : Scope :=
  { s with inline := fun i => (x.lookup i).orElse (fun _ => s.inline i) }

/-- Register the two source-side inline entries of an admitted terminal
wrapper. `underLimit` excludes the pin's run-depth error expansion.
UID allocation is supplied, but a collision between the two keys is rejected. -/
def build (uid : Path → Option Nat) (underLimit : Bool) (fuel : Nat) (root : Path)
    (body : Body) (runPath savePath : Path) : Option Entries := do
  if !underLimit then none else pure ()
  let .mk _ (.run _ label args) ← seqAt runPath body | none
  let .mk _ (.save (name, _) vars saved) ← seqAt savePath body | none
  if name.key != label.key then none else pure ()
  let some (formals, target) ← findLabel label fuel body | none
  let run ← substitute (← bindArguments formals args) target
  let save ← substitute (vars.map fun (s, _, v) => (s,v)) saved
  let i ← uid (root ++ runPath)
  let j ← uid (root ++ savePath)
  if i = j then none else some ⟨i,j,run,save⟩

/-- Actual effect-child paths in the branch-reader frame. -/
def reader (uid : Path → Option Nat) (underLimit : Bool) (fuel : Nat) (root : Path) (body : Body) : Option Entries :=
  build uid underLimit fuel root body [0,1,0,1] [1]

/-- Expected source entry: substitute the expression node at the saved
reference while preserving the latter's annotation and type. -/
def replaced (c : BodyRead.Wrapper.Control) (v : TypedProfile.Pure) : Body :=
  let .mk _ _ node := v
  .mk c.ann.savedBody (.pure (.mk c.ann.savedValue (.loaded .integer) node))

def registered (c : BodyRead.Wrapper.Control) (i j : Nat) : Entries :=
  ⟨i,j,replaced c (c.conversion .ctype (.loaded .integer)),
    replaced c (.mk c.ann.fallback (.loaded .integer) (.undef c.fallbackLoc .UB088_reached_end_of_function))⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline
