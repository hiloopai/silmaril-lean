module

public import Silmaril.Wasm.Wax.Full.Elab.Env.Defs

@[expose] public section

/-! # Elaborating calls: the calls lane

The call part of `src/lib-wax/typing.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):
`call_instruction`, `type_indirect_call`, `typed_call_args`, `check_call_targets_hint`,
`type_path_intrinsic_call`, `type_wide_arith_call`, the `TailCall`, `Path` and `Labelled`
arms of `instruction`, and the `Func_ref` arm of `type_variable_access`.

## Callee shapes

A call `f(args)` is classified by its callee (`Callee`, `classify`). The lowering
(`Lower.Calls`) uses the same classifier, so the elaborator and the lowering agree on
which instruction a call becomes:

| Callee | Condition | Lowers to (`to_wasm.ml` `Call` arm) |
| --- | --- | --- |
| `f` | `f` is a function and no local shadows it | `call $f` |
| `t[i]` | `t` is a table, not shadowed, of element type `&?ft` / `&ft` | `call_indirect $t (type $ft)` |
| `(t[i] as &ft)` | `t` is a table, not shadowed | `call_indirect $t (type $ft)` |
| `(t[i] as &fn(…) -> …)` | `t` is a table, not shadowed | `call_indirect $t (param …) (result …)` |
| `ns::name` | — | a wide-arithmetic intrinsic (`i64::add128`, …) |
| `recv.meth` | — | a method intrinsic or a struct-field call: memory and gc lanes |
| anything else | its value is `&ft`, `&?ft` or `&!ft` | `call_ref $ft` |

The named and the inline type use of `call_indirect` are kept apart: a cast to a named
type gives `(type $ft)`, a cast to an inline signature gives the inline form.

`become` (`tailCall`) elaborates as the call, then checks the callee's results against the
function's declared results (`State.returns`). It leaves no value.

## Hints

A call's `#[targets(…)]` hint is checked as `check_call_targets_hint` does: it is
rejected on a direct call, every target must be a module function not shadowed by a
local, and the frequencies may add up to at most 100%.

## What is not handled here

* Method calls (`recv.meth(…)`): memory, table, atomic, SIMD, array and numeric
  methods belong to the memory and gc lanes, and a call through a struct field needs
  the gc lane's field access.
* `v128::…` free intrinsics and `atomic::fence()` (memory lane) and `k::new`/`k::bind`
  on a continuation type (handlers lane).

  `elab?` and `Lower.Calls.lower?` decline these calls (`ownsCallee`), so the shared
  dispatcher can offer the same `call` node to the lane that owns it.
* A callee typed by another lane is elaborated through the dispatcher callback; the
  call's argument checks use `Env.check`, so reference subtyping beyond equality is the
  gc lane's.

Upstream recovers after an error and reports every diagnostic; here the first one
aborts, as everywhere in `ElabM`.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Calls

/-- A table as a `call_indirect` receiver. -/
structure TableInfo where
  addr : AddrType := .i32
  elem : RefType
  deriving Repr, Inhabited

/-- What the calls lane reads beyond `ModuleEnv`. The module lane fills it. -/
structure Env where
  /-- The declared function types (`type ft = fn(…) -> …;`), including the types the
  typer synthesizes for functions with an inline signature (`<func:f>`). -/
  funcTypes : List (String × FuncSig) := []
  /-- Each function's reference type: its type name and whether the reference is
  exact (`register_function`). -/
  funcRefs : List (String × String × Bool) := []
  tables : List (String × TableInfo) := []
  /-- The declared continuation types: a `k::name` path on one belongs to the handlers
  lane. -/
  contTypes : List String := []
  deriving Inhabited

/-- The type name upstream synthesizes for a function declared with an inline
signature. -/
def synthFuncTypeName (f : String) : String := s!"<func:{f}>"

/-- The callee of a call, classified as `call_instruction` and `to_wasm.ml` do. -/
inductive Callee (ι : Type) where
  | direct (f : Ident)
  /-- `t[i]` on a table whose elements are `&?ft`. -/
  | tableNamed (tab : Ident) (index : Instr ι) (ft : Ident)
  /-- `(t[i] as &ft)` (or `&?ft`). -/
  | tableCast (tab : Ident) (index : Instr ι) (nullable : Bool) (ft : Ident)
  /-- `(t[i] as &fn(…) -> …)`. -/
  | tableInline (tab : Ident) (index : Instr ι) (nullable : Bool) (sign : FuncType)
  | path (ns name : Ident)
  | method (recv : Instr ι) (meth : Ident)
  /-- Any other callee: a call through its function-reference value. -/
  | ref

/-- What the classifier needs to know about names at the call site. -/
structure Scope where
  isLocal : String → Bool
  isFunc : String → Bool
  table? : String → Option RefType

/-- Classify a callee. A local shadows a function or a table of the same name. -/
def classify {ι : Type} (s : Scope) (callee : Instr ι) : Callee ι :=
  let tableOf (tab : Ident) : Option RefType :=
    if s.isLocal tab.desc then none else s.table? tab.desc
  match callee.desc with
  | .get f => if s.isFunc f.desc && !s.isLocal f.desc then .direct f else .ref
  | .arrayGet (.mk (.get tab) _ _) idx =>
    match tableOf tab with
    | some ⟨_, .type_ ft⟩ => .tableNamed tab idx ft
    | _ => .ref
  | .cast (.mk (.arrayGet (.mk (.get tab) _ _) idx) _ _) (.valtype (.ref ⟨n, .type_ ft⟩)) =>
    if (tableOf tab).isSome then .tableCast tab idx n ft else .ref
  | .cast (.mk (.arrayGet (.mk (.get tab) _ _) idx) _ _) (.functype n sign) =>
    if (tableOf tab).isSome then .tableInline tab idx n sign else .ref
  | .path ns name => .path ns name
  | .structGet recv meth => .method recv meth
  | _ => .ref

/-- The wide-arithmetic intrinsics `i64::name` and their operand counts. -/
def wideArity : String → Option Nat
  | "add128" | "sub128" => some 4
  | "mul_wide_s" | "mul_wide_u" => some 2
  | _ => none

/-- Whether the calls lane owns a call with this callee. It declines:
* method calls `recv.meth(…)`: memory, table, atomic, SIMD, array and numeric methods,
  stack-switching methods, and calls through a struct field (gc);
* `v128::` paths (SIMD value intrinsics) and `atomic::fence` (memory lane, #7748);
* `k::new`/`k::bind` on a continuation type (handlers lane).

Which lane takes the SIMD value intrinsics and the numeric methods is the wiring's
decision. Every other
callee, including an unknown `ns::name`, is this lane's. `atomic::fence()` is the
memory lane's (#7748). -/
def ownsCallee {ι : Type} (env : Env) (callee : Instr ι) : Bool :=
  match callee.desc with
  | .structGet .. => false
  | .path ns n =>
    ns.desc != "v128" && !(ns.desc == "atomic" && n.desc == "fence") &&
      !env.contTypes.contains ns.desc
  | _ => true

/-- Whether a call's hint list is acceptable (`check_call_targets_hint`), given whether
the call is direct and how names resolve. `none` means it is. -/
def checkTargets (direct : Bool) (s : Scope) (h : Hints) : Option (Loc × String) := do
  let t ← h.targets
  if direct then
    return (t.loc, "A call-target hint may only prefix an indirect call. This callee is a \
      function, so the call is direct and its target is already known.")
  if let some (f, _) := t.value.find? fun (f, _) => s.isLocal f.desc || !s.isFunc f.desc then
    return (f.loc, s!"unbound function `{f.desc}`")
  let total := t.value.foldl (fun acc (_, p) => acc + p) 0
  if total > 100 then
    return (t.loc, s!"The call-target frequencies add up to {total}%, more than 100%.")
  none

/-- The diagnostic of a labelled argument outside a memory access. -/
def labelledMessage : String :=
  "Labelled arguments are only allowed for the offset, align and lane immediates of a \
  memory access."

section Elab

variable (env : Env) (recur : Instr Loc → ElabM TypedInstr)

/-- The scope at the current point of a function. -/
def scope : ElabM Scope := do
  let locals := (← get).locals
  let m ← read
  return { isLocal := fun x => (locals.lookup x).isSome
           isFunc := fun x => (m.functions.lookup x).isSome
           table? := fun x => (env.tables.lookup x).map (·.elem) }

/-- The function type `ft` names (`lookup_func_type`). -/
def funcType (loc : Loc) (ft : Ident) : ElabM FuncSig :=
  match env.funcTypes.lookup ft.desc with
  | some s => pure s
  | none => fail loc s!"Expected function type: `{ft.desc}` is not a declared function type"

/-- A reference to function `f` (`Func_ref`): `&ft`, or `&!ft` when exact. -/
def funcRefType (f : Ident) : ElabM IValType :=
  match env.funcRefs.lookup f.desc with
  | some (ft, exact) =>
    pure ⟨.ref ⟨false, if exact then .exact ⟨ft, f.loc⟩ else .type_ ⟨ft, f.loc⟩⟩, none⟩
  | none => fail f.loc s!"function `{f.desc}` has no registered type"

/-- A function used as a value: the `Func_ref` arm of `type_variable_access`. The
lowering emits `ref.func`. -/
def elabFuncRef (i : Instr Loc) (f : Ident) : ElabM TypedInstr := do
  return .mk (.get f) ⟨#[← fresh (.valtype (← funcRefType env f))], i.info⟩ i.hints

/-- One argument, refusing a labelled one (`instruction`'s `Labelled` arm). -/
def elabArg (a : Instr Loc) : ElabM TypedInstr :=
  match a.desc with
  | .labelled _ _ => fail a.info labelledMessage
  | _ => recur a

def oneValue (i : TypedInstr) : ElabM Cell :=
  match i.info.cells.toList with
  | [c] => pure c
  | _ => fail i.info.loc "an expression with one value is expected here"

/-- A heap type with the source locations of its type names dropped. -/
def eraseHeap : HeapType → HeapType
  | .type_ x => .type_ ⟨x.desc, ⟨0, 0⟩⟩
  | .exact x => .exact ⟨x.desc, ⟨0, 0⟩⟩
  | h => h

/-- Whether reference `a` is accepted where `b` is expected, deciding only equal heap
types (compared by name, not by where they were written) and nullability widening.
`none` leaves the question to `Env.check` (the gc lane's subtyping). -/
def refAccepts? (a b : RefType) : Option Bool :=
  if eraseHeap a.typ == eraseHeap b.typ then some (!a.nullable || b.nullable) else none

/-- `check` for an argument or a result. `Env.check` compares reference types
structurally, source locations included, so `&ft` written at two places would differ;
here an equal or nullability-widened reference is settled first. -/
def checkValue (loc : Loc) (c : Cell) (expected : IValType) : ElabM Unit := do
  match ← getT c, expected.typ with
  | .valtype ⟨.ref a, _⟩, .ref b =>
    match refAccepts? a b with
    | some true => pure ()
    | some false => fail loc "type mismatch"
    | none => check loc c expected
  | _, _ => check loc c expected

/-- `typed_call_args` at known parameter types. The count is checked first. -/
def elabArgs (loc : Loc) (params : List ValType) (args : List (Instr Loc)) :
    ElabM (List TypedInstr) := do
  unless params.length == args.length do
    fail loc s!"expected {params.length} arguments, {args.length} provided"
  (args.zip params).mapM fun (a, p) => do
    let a' ← elabArg recur a
    checkValue a.info (← oneValue a') (← resolveValType a.info p)
    return a'

def resultCells (loc : Loc) (results : List ValType) : ElabM (Array Cell) := do
  let cs ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  return cs.toArray

/-- The index of a table access, at the table's address type. -/
def elabIndex (tab : Ident) (idx : Instr Loc) : ElabM TypedInstr := do
  let some info := env.tables.lookup tab.desc | fail tab.loc s!"unknown table `{tab.desc}`"
  let idx' ← elabArg recur idx
  check idx.info (← oneValue idx') (if info.addr == .i64 then i64 else i32)
  return idx'

/-- A cast of a table element to a function type is within the function hierarchy. -/
def checkFuncTable (tab : Ident) : ElabM Unit := do
  let some info := env.tables.lookup tab.desc | fail tab.loc s!"unknown table `{tab.desc}`"
  match info.elem.typ with
  | .func | .noFunc => pure ()
  | .type_ t | .exact t =>
    if (env.funcTypes.lookup t.desc).isNone then
      fail tab.loc s!"table `{tab.desc}` does not hold function references"
  | _ => fail tab.loc s!"table `{tab.desc}` does not hold function references"

/-- A call (`call_instruction`): classify the callee, elaborate it and the arguments,
and leave the callee's results. -/
def elabCall (i : Instr Loc) (callee : Instr Loc) (args : List (Instr Loc)) :
    ElabM TypedInstr := do
  let loc := i.info
  let s ← scope env
  let shape := classify s callee
  let direct := match shape with | .direct _ => true | _ => false
  if let some (l, m) := checkTargets direct s i.hints then fail l m
  let node (callee' : TypedInstr) (args' : List TypedInstr) (cells : Array Cell) :
      TypedInstr := .mk (.call callee' args') ⟨cells, loc⟩ i.hints
  let indirect (tab : Ident) (idx : Instr Loc) (sig : FuncSig) (elem : IValType)
      (wrap : TypedInstr → TypedInstr) : ElabM TypedInstr := do
    -- The callee is typed first, then the arguments (`type_indirect_call`).
    let idx' ← elabIndex env recur tab idx
    let get' : TypedInstr := .mk (.get tab) ⟨#[], tab.loc⟩ {}
    let access : TypedInstr :=
      .mk (.arrayGet get' idx') ⟨#[← fresh (.valtype elem)], callee.info⟩ callee.hints
    let args' ← elabArgs recur loc sig.params args
    return node (wrap access) args' (← resultCells loc sig.results)
  match shape with
  | .direct f => do
    let some sig := (← read).functions.lookup f.desc | fail f.loc s!"unbound function `{f.desc}`"
    let cells ← match env.funcRefs.lookup f.desc with
      | some _ => pure #[← fresh (.valtype (← funcRefType env f))]
      | none => pure #[]
    let callee' : TypedInstr := .mk (.get f) ⟨cells, callee.info⟩ callee.hints
    let args' ← elabArgs recur loc sig.params args
    return node callee' args' (← resultCells loc sig.results)
  | .tableNamed tab idx ft => do
    let sig ← funcType env callee.info ft
    let elem := (env.tables.lookup tab.desc).map (·.elem) |>.getD ⟨true, .type_ ft⟩
    indirect tab idx sig ⟨.ref elem, none⟩ id
  | .tableCast tab idx n ft => do
    checkFuncTable env tab
    let sig ← funcType env callee.info ft
    let target : ValType := .ref ⟨n, .type_ ft⟩
    let elem := (env.tables.lookup tab.desc).map (·.elem) |>.getD ⟨true, .func⟩
    indirect tab idx sig ⟨.ref elem, none⟩ fun a =>
      .mk (.cast a (.valtype target)) ⟨#[], callee.info⟩ callee.hints
  | .tableInline tab idx n sign => do
    checkFuncTable env tab
    let sig : FuncSig := ⟨sign.params.map (·.desc.2), sign.results⟩
    let elem := (env.tables.lookup tab.desc).map (·.elem) |>.getD ⟨true, .func⟩
    indirect tab idx sig ⟨.ref elem, none⟩ fun a =>
      .mk (.cast a (.functype n sign)) ⟨#[], callee.info⟩ callee.hints
  | .path ns name => do
    let pathNode (args' : List TypedInstr) (cells : Array Cell) : TypedInstr :=
      node (.mk (.path ns name) ⟨#[], callee.info⟩ {}) args' cells
    match ns.desc, name.desc with
    | "i64", n => do
      let some k := wideArity n | fail callee.info s!"unknown intrinsic `i64::{n}`"
      let args' ← elabArgs recur loc (List.replicate k .i64) args
      return pathNode args' #[← fresh (.valtype i64), ← fresh (.valtype i64)]
    | "v128", _ => fail callee.info "a `v128::` intrinsic is not the calls lane's (`ownsCallee`)"
    | n, _ =>
      if env.contTypes.contains n then
        fail callee.info "a continuation constructor is not the calls lane's (`ownsCallee`)"
      else fail callee.info s!"unknown intrinsic `{ns.desc}::{name.desc}`"
  | .method _ _ =>
    fail callee.info "a method call is not the calls lane's (`ownsCallee`)"
  | .ref => do
    -- `t[i]` on a table of abstract `&?func` elements has no function type to call.
    if let .arrayGet (.mk (.get tab) _ _) _ := callee.desc then
      if !s.isLocal tab.desc then
        if let some ⟨_, .func⟩ := s.table? tab.desc then fail callee.info "Expected function."
    let callee' ← recur callee
    let c ← oneValue callee'
    let sig ← match ← getT c with
      | .valtype ⟨.ref ⟨_, .type_ ft⟩, _⟩ | .valtype ⟨.ref ⟨_, .exact ft⟩, _⟩ =>
        funcType env callee.info ft
      | .error => fail callee.info "the callee failed to elaborate"
      | .unknown | .unknownRef =>
        fail callee.info "the callee's type is unknown, so the call cannot be compiled"
      | _ => fail callee.info "Expected function."
    let args' ← elabArgs recur loc sig.params args
    return node callee' args' (← resultCells loc sig.results)

/-- Check a tail call's results against the function's declared results
(`State.returns`), then leave the stack polymorphic, like `return`. -/
def checkTail (loc : Loc) (cells : Array Cell) : ElabM Unit := do
  let rets := (← get).returns
  unless cells.size == rets.size do
    fail loc s!"the callee returns {cells.size} values, the function returns {rets.size}"
  for (c, r) in cells.toList.zip rets.toList do
    match ← getT r with
    | .valtype t => checkValue loc c t
    | _ => fail loc "the function's result type is not settled"
  modify fun s => { s with reachable := false }

/-- A stack-switching operation written as a call (`c.resume(…)`, `k::new(…)`), to
which `become` cannot apply (`become_on_stack_switching`). -/
def isStackSwitching {ι : Type} (env : Env) (callee : Instr ι) : Bool :=
  match callee.desc with
  | .structGet _ m => ["resume", "resume_throw", "resume_throw_ref", "switch"].contains m.desc
  | .path ns _ => env.contTypes.contains ns.desc
  | _ => false

/-- `become f(args)` (the `TailCall` arm of `instruction`): typed exactly as the call,
then its results are checked against the function's declared results. It leaves no
value, and what follows is unreachable.

The tail call is always this lane's, whoever owns the call. A call this lane does not
own (`become mem.grow(n)`, `become atomic::fence()`) is elaborated through the
dispatcher as a plain `call` node, and the result is re-tagged as a tail call. Its
annotation keeps the call's result cells, so the owning lane can lower the inner call
from the same annotation; the cells are never counted, since the point after a tail
call is unreachable. -/
def elabTailCall (i : Instr Loc) (callee : Instr Loc) (args : List (Instr Loc)) :
    ElabM TypedInstr := do
  if isStackSwitching env callee then
    fail i.info "`become` cannot apply to a stack-switching operation."
  if ownsCallee env callee then
    let call ← elabCall env recur i callee args
    let .call callee' args' := call.desc | fail i.info "a tail call needs a call"
    checkTail i.info call.info.cells
    return .mk (.tailCall callee' args') ⟨#[], i.info⟩ i.hints
  else
    let call ← recur (.mk (.call callee args) i.info i.hints)
    let .call callee' args' := call.desc
      | fail i.info "`become` cannot apply to a stack-switching operation."
    checkTail i.info call.info.cells
    return .mk (.tailCall callee' args') ⟨call.info.cells, i.info⟩ i.hints

/-- The calls lane's entry: a `call` whose callee this lane owns (`ownsCallee`), every
`tailCall`, a bare `path` and a stray `labelled`. Any other instruction, including a
call whose callee is a method, a `v128::` intrinsic, `atomic::fence` or a continuation
constructor, is not this lane's (`none`): the dispatcher offers it to another lane. -/
def elab? (i : Instr Loc) : Option (ElabM TypedInstr) :=
  match i.desc with
  | .call f args => if ownsCallee env f then some (elabCall env recur i f args) else none
  | .tailCall f args => some (elabTailCall env recur i f args)
  | .path ns name =>
    some (fail i.info s!"The qualified name `{ns.desc}::{name.desc}` can only be used as a \
      function call.")
  | .labelled _ _ => some (fail i.info labelledMessage)
  | _ => none

end Elab

end Silmaril.Wasm.Wax.Full.Elab.Calls
