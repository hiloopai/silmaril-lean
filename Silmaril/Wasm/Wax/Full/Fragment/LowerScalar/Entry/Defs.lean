module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Sequence.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs

@[expose] public section

/-! # Function entry for the scalar subprofile: definitions

The scalar theorems assume three local environments: `EnvOk` for the full elaborator,
`VarsAgree` for the fragment and `LocalsAgree` for the full lowering and the resolver. This
module names what each production pipeline builds at function entry, from a list of scalar
parameters `ps` (an optional name and a scalar type each).

* `paramsΓ ps`: the local environment. A name maps to its parameter's position and type; a
  repeated name maps to its last parameter.
* **Full elaborator.** `bindParamsM` and `funcBody` split `Elab.elabFuncWith` into binding
  the parameters and the rest (`elabFuncWith_eq`). `bindParam` is the binding of one scalar
  parameter, and `paramState ps` the state after all of them, from the empty state that
  `Elab.run` starts with.
* **Fragment.** `fragParamVars` is the variable list that the fragment's module elaborator
  (`Wax.Elab`) builds for a function's parameters.
* **Lowering.** `lowerEntry` is the state in which `Lower.lowerFuncWith` lowers a body
  (`lowerFuncWith_eq`). `paramIds ps` is the parameter part of the resolver's local space.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- The full parameter list of scalar parameters. -/
def toParams (ps : List (Option Ident × Scalar)) : List (Option Ident × Wax.Full.ValType) :=
  ps.map fun p => (p.1, p.2.full)

/-- The binding of one scalar parameter: a fresh cell at its type, bound to its name. -/
def bindParam (σ : State) : Option Ident × Scalar → State
  | (none, _) => σ
  | (some n, k) =>
    { σ with store := (σ.store.make (.valtype ⟨k.full, none⟩)).2,
             locals := (n.desc, ⟨(σ.store.make (.valtype ⟨k.full, none⟩)).1, n.loc⟩) :: σ.locals }

/-- The state after binding scalar parameters, from the empty state. -/
def paramState (ps : List (Option Ident × Scalar)) : State := ps.foldl bindParam {}

/-- Named parameters with their positions and types, last first. -/
def paramEntries (ps : List (Option Ident × Scalar)) : List (String × Nat × Scalar) :=
  (ps.zipIdx.filterMap fun (p, i) => p.1.map fun n => (n.desc, i, p.2)).reverse

/-- The local environment of scalar parameters. -/
def paramsΓ (ps : List (Option Ident × Scalar)) : ScalarLocals :=
  fun x => (paramEntries ps).lookup x

/-- The names of the named parameters. -/
def paramNames (ps : List (Option Ident × Scalar)) : List String := ps.filterMap (·.1.map (·.desc))

/-- The parameters' identifiers, in order, as the resolver's local space lists them. -/
def paramIds (ps : List (Option Ident × Scalar)) : List (Option String) := ps.map (·.1.map (·.desc))

/-- The fragment's parameter variables (`Wax.Elab` module elaboration). -/
def fragParamVars (names : List (Option String)) (tys : List Silmaril.Wasm.ValType) :
    List (String × Nat × Silmaril.Wasm.ValType) :=
  ((names.zip tys).zipIdx.filterMap fun (p, i) => p.1.map fun n => (n, i, p.2)).reverse

/-- The parameter binding of `elabFuncWith`. -/
def bindParamsM (params : List (Option Ident × Wax.Full.ValType)) : ElabM PUnit :=
  forIn params PUnit.unit fun p _ => do
    if let some n := p.1 then
      bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc p.2))) n.loc
    pure (.yield PUnit.unit)

/-- The rest of `elabFuncWith`, after the parameters are bound. -/
def funcBody (cfg : Config) (results : List Wax.Full.ValType) (body : List (Instr Loc)) (loc : Loc)
    (label : Option Label) : ElabM (List TypedInstr) := do
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  modify fun s => { s with returns := rets.toArray }
  let single ← match results with
    | [r] => some <$> resolveValType loc r
    | _ => pure none
  let ((body', stack, reach), _) ← withLabel (label.map (·.desc)) (some rets.toArray) do
    (mkHooks cfg).elabSeqAt single body
  -- Whether the last statement falls through (its end reachable from its entry, a nested
  -- divergence inside it aside), as it left `State.reachable` (`seqWith`); read only when
  -- the frame is reachable, i.e. no stack-polymorphic instruction ran in it.
  let lastFallsThrough := (← get).reachable
  if reach then
    -- A block whose results were inferred, that is the last statement, and that does not
    -- fall through (it ends in `return`, `unreachable`, …) takes the function's results when
    -- nothing else is on the stack: WebAssembly still types its end, and upstream infers
    -- them from the context (`loop { return e; }` as the body's value is
    -- `loop (result i32)`).
    if retagLastBlock body' stack lastFallsThrough rets.toArray then
      pure (retagLast body' rets.toArray)
    else do
      unless stack.size == results.length do
        fail loc s!"the body leaves {stack.size} values, the function returns {results.length}"
      checkValues (mkHooks cfg) loc stack rets.toArray
      pure body'
  else do
    -- After a stack-polymorphic instruction: the values pushed after it match the results'
    -- suffix (`checkEnd`).
    checkEnd (mkHooks cfg) loc false stack rets.toArray
    pure body'

/-- The lowering of one parameter at function entry: a named one gets a fresh Wasm name. -/
def lowerParam (s : Lower.LState) (p : Located (Option Ident × Wax.Full.ValType)) : Lower.LState :=
  match p.desc.1 with
  | some id => let (w, ns) := s.ns.add id.desc; { s with ns, locals := (id.desc, w) :: s.locals }
  | none => s

/-- The lowering state in which `lowerFuncWith` lowers a body. -/
def lowerEntry (label : Option Label) (params : List (Located (Option Ident × Wax.Full.ValType))) :
    Lower.LState :=
  params.foldl lowerParam
    { retLabel := label.map (·.desc, 0), labels := (label.map (·.desc)).toList }

end Silmaril.Wasm.Wax.Full.Fragment
