module

public import Silmaril.Wasm.Wax.Full.Elab.Typed.Defs

@[expose] public section

/-! # The typing environment

The context of the typer, modelled on `src/lib-wax/typing_env.mli` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing_env.mli)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):
* `ModuleEnv` is the module-wide name tables (`module_context`): value-type aliases,
  functions, globals, and the tables of the other lanes (tags, memories, tables,
  segments).
* `State` is the per-function state: the inference store, the local scope, the
  labels with their result cells, and the return cells.
* `ElabM` is the elaboration monad. The first diagnostic aborts elaboration. Upstream
  recovers and reports every error, but it accepts or rejects the same modules.

## Lanes

The typer is split into lanes that share this environment and can be developed
independently. Each lane owns the instructions in its row; an instruction no lane
handles yet is an error, never accepted silently.

| Lane | Upstream (`typing.ml`) | Instructions |
| --- | --- | --- |
| numeric | `type_arith`, literals, `type_cast` (numeric part) | `int`, `float`, `char`, `binOp`, `unOp`, numeric `as`, numeric methods |
| locals | `type_variable_access`, `type_let` | `get`, `set`, `tee`, `let_`, `sequence`, `hole` |
| control | `type_block_construct`, `type_branch` | blocks, `if`, `loop`, `while`, `br*`, `return`, `select`, `dispatch`, `match` |
| calls | `type_call` paths | `call`, `tailCall`, `path` functions |
| gc | `type_aggregate_access`, `type_cast` (references), struct/array literals | `struct*`, `array*`, `cast`, `test`, `nonNull`, `null`, `br_on_cast*` |
| memory | `type_mem_method_call`, `type_atomic_method_call`, `type_simd_*` | memory, table, atomic and SIMD methods |
| handlers | `type_exception`, `type_stack_switching` | `throw*`, `try*`, `cont*`, `suspend`, `resume*`, `switch`, `on` |
| module | `Typing.f` field passes | declarations, imports, exports, aliases, `#[if]` |

The numeric and locals lanes are implemented (`Elab.Numeric`, `Elab.Body`).
-/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- A diagnostic: the first error met. -/
structure Diag where
  loc : Loc
  message : String
  deriving Repr, Inhabited

/-- A function's signature. -/
structure FuncSig where
  params : List ValType
  results : List ValType
  deriving Repr, Inhabited

/-- The module-wide tables (`module_context`). The module driver (`Lower.Module`)
fills every table in source order. The tables for the gc, memory and handlers lanes are
published here so those lanes can be written against them. -/
structure ModuleEnv where
  aliases : List (String × ValType) := []
  /-- `types`: each defined type with its subtype, recursion groups flattened. -/
  types : List (String × SubType) := []
  /-- The recursion groups of `types`, as names in declaration order: each declared
  `rec` group, and a singleton for every other type (synthesized ones included). Empty
  when the producer of the environment does not record them. -/
  recGroups : List (List String) := []
  functions : List (String × FuncSig) := []
  /-- Mutability and type. -/
  globals : List (String × Bool × ValType) := []
  /-- `tags`: each tag's signature. -/
  tags : List (String × FuncType) := []
  /-- `memories`: address type, page size exponent (`none` is 64 KiB), shared. -/
  memories : List (String × AddrType × Option Nat × Bool) := []
  /-- `tables`: address type and element type. -/
  tables : List (String × AddrType × RefType) := []
  /-- `elems`: each element segment's reference type. -/
  elems : List (String × RefType) := []
  /-- `datas`: the named data segments. -/
  datas : List String := []
  /-- With owner scopes (`Lower.OwnerScopes`): the decisions of the run whose environment
  this is, by conditional span (`none`: not reached, or no owner mode). -/
  selection : Loc → Option Bool := fun _ => none
  /-- With owner replay (`Config.replay`): the run whose environment this is. -/
  run : Nat := 0
  /-- With owner replay: whether this is the run whose elaboration is lowered (the run
  owning the function's scope, replayed last). -/
  replayFinal : Bool := true
  deriving Inhabited

/-- A local: its cell and where it was declared. -/
structure LocalInfo where
  cell : Cell
  decl : Loc
  deriving Inhabited

/-- An enclosing label (`control_types`). A branch to it delivers values of its target
types. For a block whose results are being inferred (`Collecting`), the branches'
values are collected instead and joined when the block ends. -/
structure LabelInfo where
  name : Option String
  /-- The declared branch-target types, or `none` while they are being inferred. -/
  targets : Option (Array Cell)
  /-- The values delivered by branches, while inferring. -/
  collected : List (Array Cell) := []
  /-- Whether some branch targets the label. -/
  taken : Bool := false
  deriving Inhabited

/-- The per-function state. -/
structure State where
  store : Store := {}
  /-- The scope, innermost binding first. -/
  locals : List (String × LocalInfo) := []
  /-- The enclosing labels, innermost first. -/
  labels : List LabelInfo := []
  returns : Array Cell := #[]
  /-- Whether the current point is reachable. After a branch, `return` or
  `unreachable` the stack is polymorphic, and the end-of-block stack check is skipped. -/
  reachable : Bool := true
  /-- The cells of locals declared without an initializer at a non-defaultable type (a
  non-null reference) and not yet assigned (`initialized_locals`). Assignments inside a
  block do not outlive it, as in WebAssembly's local initialization. -/
  uninit : List Cell := []
  /-- The stack values the holes `_` of the current statement stand for, each with the
  source location of its hole, in emission order (`with_holes`). -/
  holes : List (Loc × Cell) := []
  /-- The values a statement-level block with parameters took off the stack, for the
  block to check against its parameter types. -/
  blockArgs : Array Cell := #[]
  /-- Whether the instruction being elaborated is a statement-level `dispatch` or `match`:
  `seqWith` sets it on an inline statement (`Elab.inlineStatement`), and the `dispatch` or
  `match` takes it at once (`Control.inlineBody`). It then continues from the stack its
  statement took (`blockArgs`), and the values it leaves stay on that stack, as upstream
  types it in statement position (`toplevel_instruction`). Anywhere else it is false. -/
  inlineEntry : Bool := false
  /-- The uninitialized locals at the end of the last statement sequence, before
  `seqWith` restores them (a statement-level `#[if]` keeps what every branch
  initialized). -/
  seqUninit : List Cell := []
  /-- With owner replay: the typed content of each statement-level branch, recorded by
  the run that owns it, by the `#[if]` instruction's span and the side. -/
  replayed : List ((Loc × Bool) × List TypedInstr) := []
  /-- With owner replay: how many unselected sides an earlier-replayed run left without
  their owner's recording (a placeholder; never lowered, never recorded inside). -/
  unfilled : Nat := 0
  deriving Inhabited

abbrev ElabM := ReaderT ModuleEnv (StateT State (Except Diag))

def fail {α : Type} (loc : Loc) (message : String) : ElabM α := throw ⟨loc, message⟩

def fresh (v : InferredType) : ElabM Cell :=
  modifyGet fun s => let (c, st) := s.store.make v; (c, { s with store := st })

def getT (c : Cell) : ElabM InferredType := return (← get).store.get c
def setT (c : Cell) (v : InferredType) : ElabM Unit :=
  modify fun s => { s with store := s.store.set c v }
def mergeT (a b : Cell) (v : InferredType) : ElabM Unit :=
  modify fun s => { s with store := s.store.merge a b v }

/-- `unalias`: expand an alias use to the value type it stands for, recording the alias.
A cyclic or unknown alias is an error. -/
def resolveValType (loc : Loc) (t : ValType) : ElabM IValType := do
  let env ← read
  let rec go : Nat → ValType → Option String → ElabM IValType
    | 0, _, _ => fail loc "a value-type alias is cyclic"
    | n + 1, .alias a, first => match env.aliases.lookup a.desc with
      | some t' => go n t' (first <|> some a.desc)
      | none => fail a.loc s!"unknown type alias `{a.desc}`"
    | _, t, first => pure ⟨t, first⟩
  go (env.aliases.length + 1) t none

/-- Bring a local into scope (shadowing). -/
def bindLocal (name : String) (c : Cell) (loc : Loc) : ElabM Unit :=
  modify fun s => { s with locals := (name, ⟨c, loc⟩) :: s.locals }

/-- Run with the scope restored afterwards. -/
def withScope {α : Type} (k : ElabM α) : ElabM α := do
  let saved := (← get).locals
  let r ← k
  modify fun s => { s with locals := saved }
  return r

/-- `resolve_variable`: a local first, then a global, then a function. -/
inductive Variable where
  | local_ (info : LocalInfo)
  | global (mutable : Bool) (typ : ValType)
  | func (sig : FuncSig)

def resolveVariable (x : Ident) : ElabM Variable := do
  match (← get).locals.lookup x.desc with
  | some l => return .local_ l
  | none =>
    let env ← read
    match env.globals.lookup x.desc with
    | some (m, t) => return .global m t
    | none => match env.functions.lookup x.desc with
      | some f => return .func f
      | none => fail x.loc s!"unbound variable `{x.desc}`"

/-- Whether `actual` is accepted where `expected` is required, settling a flexible or
unknown value at the expected type (the numeric and null arms of upstream `subtype`).
Reference subtyping beyond equality belongs to the gc lane and is reported. -/
def check (loc : Loc) (c : Cell) (expected : IValType) : ElabM Unit := do
  let ok ← match ← getT c, expected.typ with
    | .valtype t, e =>
      if t.typ.same e then pure true
      else match t.typ, e with
        | .ref _, .ref _ => fail loc "reference subtyping is not elaborated yet (gc lane)"
        | _, _ => pure false
    | .number, .i32 | .number, .i64 | .number, .f32 | .number, .f64
    | .int, .i32 | .int, .i64 | .float, .f32 | .float, .f64
    | .largeInt, .i64 | .largeInt, .f32 | .largeInt, .f64 => do
      setT c (.valtype expected); pure true
    | .null, .ref r => if r.nullable then do setT c (.valtype expected); pure true else pure false
    | .unknown, _ => do setT c (.valtype expected); pure true
    | .unknownRef, .ref _ => do setT c (.valtype expected); pure true
    | .error, _ => pure true
    | _, _ => pure false
  unless ok do fail loc "type mismatch"

end Silmaril.Wasm.Wax.Full.Elab
