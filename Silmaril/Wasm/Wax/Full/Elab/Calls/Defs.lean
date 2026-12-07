module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

@[expose] public section

/-! # Elaborating calls: the calls lane

The call part of `src/lib-wax/typing.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):
`call_instruction`, `type_indirect_call`, `typed_call_args`, `check_call_targets_hint`,
`type_path_intrinsic_call`, `type_wide_arith_call`, the `TailCall`, `Path` and `Labelled`
arms of `instruction`, and the `Func_ref` arm of `type_variable_access`.

It is registered as `Calls.lane` (`Elab.Registry`), and must be the **last**
call-taking lane: the memory, SIMD, gc (array methods) and handlers lanes claim their
method calls first. The scalar numeric methods `e.m(…)` are the numeric
lane's (`Elab.Methods`), registered before this one.

## Callee shapes

A call `f(args)` is classified by its callee (`Callee`, `classify`). The typed tree records
the choice (a callee or table receiver that is a name carries no cells), and the
lowering reads it back (`Lower.Calls.classifyTyped`):

| Callee | Condition | Lowers to (`to_wasm.ml` `Call` arm) |
| --- | --- | --- |
| `f` | `f` is a function and no local shadows it | `call $f` |
| `t[i]` | `t` is a table, not shadowed, of element type `&?ft` / `&ft` | `call_indirect $t (type $ft)` |
| `(t[i] as &ft)` | `t` is a table, not shadowed | `call_indirect $t (type $ft)` |
| `(t[i] as &fn(…) -> …)` | `t` is a table, not shadowed | `call_indirect $t (param …) (result …)` |
| `ns::name` | — | a wide-arithmetic intrinsic (`i64::add128`, …) |
| anything else, including `s.f` | its value is `&ft`, `&?ft` or `&!ft` | `call_ref $ft` |

The named and the inline type use of `call_indirect` are kept apart: a cast to a named
type gives `(type $ft)`, a cast to an inline signature gives the inline form.

`become` (`tailCall`) elaborates as the call, then checks the callee's results against the
function's declared results (`State.returns`). It leaves no value.

## Hints

A call's `#[targets(…)]` hint is checked as `check_call_targets_hint` does: it is
rejected on a direct call, every target must be a module function not shadowed by a
local, and the frequencies may add up to at most 100%.

## What is not handled here

* Method intrinsics `recv.meth(…)`: memory, table, atomic and stack-switching methods,
  SIMD vector ops (SIMD value lane), scalar numeric methods (numeric lane), array bulk
  operations (gc). Those lanes claim them first; the calls lane is tried **last**.
  A method call no lane claims is a call through a struct field, as upstream's
  `type_indirect_call`: the callee `s.f` is elaborated through the dispatcher (gc
  lane's `struct.get`) and the call is a `call_ref`.
* `v128::…` paths (SIMD value lane), `atomic::fence()` (memory lane) and
  `k::new`/`k::bind` on a continuation type (handlers lane): `elab?` and
  `Lower.Calls.lower?` decline these (`ownsCallee`).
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

/-- What the calls lane reads of the module, in the shape it uses. `envOf` derives it
from `ModuleEnv`. -/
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

/-- The calls lane's view of `ModuleEnv`: declared function and continuation types,
and tables. -/
def envOf (m : ModuleEnv) : Env where
  funcTypes := m.types.filterMap fun (n, st) => match st.typ with
    | .func ft => some (n, ⟨ft.params.map (·.desc.2), ft.results⟩)
    | _ => none
  -- `ModuleEnv` does not record a function's reference type: `laneWith` takes it.
  funcRefs := []
  tables := m.tables.map fun (n, a, r) => (n, { addr := a, elem := r })
  contTypes := m.types.filterMap fun (n, st) => match st.typ with
    | .cont _ => some n
    | _ => none

/-- The namespace marking a function used as a value in the typed tree:
`.path ⟨"<func>", _⟩ f`, which the lowering emits as `ref.func $f`. It is not a valid
identifier, so it never comes from source. -/
def funcRefMarker : String := "<func>"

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
  | _ => .ref

/-- The wide-arithmetic intrinsics `i64::name` and their operand counts. -/
def wideArity : String → Option Nat
  | "add128" | "sub128" => some 4
  | "mul_wide_s" | "mul_wide_u" => some 2
  | _ => none

/-- Whether the calls lane owns a call with this callee. It declines `v128::` paths
(SIMD value lane), `atomic::fence` (memory lane, #7748) and `k::new`/`k::bind` on a
continuation type (handlers lane). Every other callee is this lane's, including an
unknown `ns::name` and a method call `recv.meth(…)`: the method lanes are tried before
this one, so a method call that reaches it is a call through a struct field. -/
def ownsCallee {ι : Type} (env : Env) (callee : Instr ι) : Bool :=
  match callee.desc with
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

variable (env : Env) (h : Hooks)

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
typed node is `.path ⟨"<func>", _⟩ f` (`funcRefMarker`), so the lowering tells it from a
global read; it emits `ref.func`. -/
def elabFuncRef (i : Instr Loc) (f : Ident) : ElabM TypedInstr := do
  let marker : Ident := ⟨funcRefMarker, f.loc⟩
  return .mk (.path marker f) ⟨#[← fresh (.valtype (← funcRefType env f))], i.info⟩ i.hints

/-- One argument, refusing a labelled one (`instruction`'s `Labelled` arm). -/
def elabArg (a : Instr Loc) : ElabM TypedInstr :=
  match a.desc with
  | .labelled _ _ => fail a.info labelledMessage
  | _ => h.elabInstr a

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

/-- `check` for an argument or a result: the shared reference relation (`RefOps.sub`,
the gc lane's) when it is wired; otherwise equal heap types by name and nullability
widening, since `Env.check` compares reference types with their source locations. -/
def checkValue (loc : Loc) (c : Cell) (expected : IValType) : ElabM Unit := do
  match ← getT c, expected.typ with
  | .valtype ⟨.ref a, _⟩, .ref b =>
    match ← h.refs.sub loc c expected with
    | some true => pure ()
    | some false => fail loc "type mismatch"
    | none => match refAccepts? a b with
      | some true => pure ()
      | some false => fail loc "type mismatch"
      | none => check loc c expected
  | _, _ => checkWith h loc c expected

/-- `typed_call_args` at known parameter types, in check position (`Hooks.elabChecked`).
The count is checked first. -/
def elabArgs (loc : Loc) (params : List ValType) (args : List (Instr Loc)) :
    ElabM (List TypedInstr) := do
  unless params.length == args.length do
    fail loc s!"expected {params.length} arguments, {args.length} provided"
  (args.zip params).mapM fun (a, p) => do
    -- `typed_check`: each argument is elaborated in check position against its
    -- parameter, so a lane can use the expected type (a struct literal `{x: 1}` takes
    -- the parameter's struct type, `annotate_omitted_block` types a diverging block).
    if let .labelled _ _ := a.desc then fail a.info labelledMessage
    h.elabChecked (← resolveValType a.info p) a

def resultCells (loc : Loc) (results : List ValType) : ElabM (Array Cell) := do
  let cs ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  return cs.toArray

/-- The index of a table access, at the table's address type. -/
def elabIndex (tab : Ident) (idx : Instr Loc) : ElabM TypedInstr := do
  let some info := env.tables.lookup tab.desc | fail tab.loc s!"unknown table `{tab.desc}`"
  let idx' ← elabArg h idx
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

/-- The fields of the state an operand typed first could change and an argument typed after
it could observe, compared before and after the operand: everything but the inference
store (which only gains cells and settles types) and the holes (each taken by its own
location). -/
def effectFree (before after : State) : Bool :=
  after.uninit == before.uninit && after.reachable == before.reachable &&
    after.seqUninit == before.seqUninit && after.blockArgs == before.blockArgs &&
    after.inlineEntry == before.inlineEntry && after.returns == before.returns &&
    after.labels.length == before.labels.length &&
    after.locals.map (fun (n, li) => (n, li.cell)) == before.locals.map (fun (n, li) => (n, li.cell))

/-- `type_trailing_operand`, for an operand emitted **last** but typed **first** for its type
(a `call_ref` callee, a `call_indirect` table index): its type gives the arguments'
parameter types, but in WebAssembly the arguments run before it. So, as upstream
requires of the initialized-locals analysis:
* a read in the operand of a local that an argument initializes is accepted (upstream
  defers it and re-checks it at the operand's emission slot);
* the operand's own writes (`x := …` in the callee) are not visible to the arguments.

`op` elaborates the operand and `key` names its type (compared between runs); `rest`
elaborates the arguments from that type. When `op` succeeds on the current state and has
no effect the arguments could observe (`effectFree`: it initializes nothing, binds
nothing, does not diverge), it is used as it is (the usual case, one elaboration). A
failed attempt leaves no trace: `tryCatch` resumes from the state before it. Otherwise its
type is first discovered with no local considered uninitialized, the state is restored
(so nothing it recorded survives), the arguments are elaborated, and the operand is
elaborated again in its emission position, where its reads are checked against the
locals initialized so far and its writes follow the arguments'. That run must give the
same type. -/
def trailingOperand {α κ β : Type} [BEq κ] (loc : Loc) (op : ElabM α) (key : α → ElabM κ)
    (rest : κ → ElabM β) : ElabM (α × β) := do
  let s0 ← get
  let fast ← tryCatch (do let a ← op; pure (some (a, ← key a))) (fun _ => pure none)
  match fast with
  | some (a, k) =>
    if effectFree s0 (← get) then
      return (a, ← rest k)
    set s0
    slow
  | none =>
    -- `tryCatch` already resumes from the state before the attempt; restored explicitly.
    set s0
    slow
where
  slow : ElabM (α × β) := do
    let s0 ← get
    -- Type discovery only: every local counts as initialized, and the state is restored.
    modify fun s => { s with uninit := [] }
    let k ← key (← op)
    set s0
    let b ← rest k
    -- The emission slot: the reads are checked, and the writes take effect, after the
    -- arguments'.
    let a ← op
    unless (← key a) == k do
      fail loc "not lowered yet: the callee's type depends on the order of evaluation (calls lane)"
    return (a, b)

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
    -- The callee (the table index) is typed first, then the arguments
    -- (`type_indirect_call`); it is emitted last (`trailingOperand`).
    let (idx', args') ← trailingOperand loc (elabIndex env h tab idx) (fun _ => pure ())
      fun _ => elabArgs h loc sig.params args
    let get' : TypedInstr := .mk (.get tab) ⟨#[], tab.loc⟩ {}
    let access : TypedInstr :=
      .mk (.arrayGet get' idx') ⟨#[← fresh (.valtype elem)], callee.info⟩ callee.hints
    return node (wrap access) args' (← resultCells loc sig.results)
  match shape with
  | .direct f => do
    let some sig := (← read).functions.lookup f.desc | fail f.loc s!"unbound function `{f.desc}`"
    -- The callee is a name, not a value: no cells. The lowering reads a `.get` callee
    -- with no cells as a direct call (`Lower.Calls.classifyTyped`).
    let callee' : TypedInstr := .mk (.get f) ⟨#[], callee.info⟩ callee.hints
    let args' ← elabArgs h loc sig.params args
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
      let args' ← elabArgs h loc (List.replicate k .i64) args
      return pathNode args' #[← fresh (.valtype i64), ← fresh (.valtype i64)]
    | "v128", _ => fail callee.info "a `v128::` intrinsic is not the calls lane's (`ownsCallee`)"
    | n, _ =>
      if env.contTypes.contains n then
        fail callee.info "a continuation constructor is not the calls lane's (`ownsCallee`)"
      else fail callee.info s!"unknown intrinsic `{ns.desc}::{name.desc}`"
  | .ref => do
    -- `t[i]` on a table of abstract `&?func` elements has no function type to call.
    if let .arrayGet (.mk (.get tab) _ _) _ := callee.desc then
      if !s.isLocal tab.desc then
        if let some ⟨_, .func⟩ := s.table? tab.desc then fail callee.info "Expected function."
    -- The callee is typed first for its function type, but emitted after the arguments
    -- (`type_indirect_call`, `trailingOperand`).
    let typeName (callee' : TypedInstr) : ElabM String := do
      let c ← oneValue callee'
      match ← getT c with
      | .valtype ⟨.ref ⟨_, .type_ ft⟩, _⟩ | .valtype ⟨.ref ⟨_, .exact ft⟩, _⟩ => pure ft.desc
      | .error => fail callee.info "the callee failed to elaborate"
      | .unknown | .unknownRef =>
        fail callee.info "the callee's type is unknown, so the call cannot be compiled"
      | _ => fail callee.info "Expected function."
    let (callee', (args', sig)) ← trailingOperand loc (h.elabInstr callee) typeName fun ft => do
      let sig ← funcType env callee.info ⟨ft, callee.info⟩
      return (← elabArgs h loc sig.params args, sig)
    return node callee' args' (← resultCells loc sig.results)

/-- Check a tail call's results against the function's declared results
(`State.returns`), then leave the stack polymorphic, like `return`. -/
def checkTail (loc : Loc) (cells : Array Cell) : ElabM Unit := do
  let rets := (← get).returns
  unless cells.size == rets.size do
    fail loc s!"the callee returns {cells.size} values, the function returns {rets.size}"
  for (c, r) in cells.toList.zip rets.toList do
    match ← getT r with
    | .valtype t => checkValue h loc c t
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
  -- A method call goes through the dispatcher even when this lane owns it: the gc
  -- lane's array methods (`a.fill(…)`) come before the struct-field fallback.
  let viaDispatcher := match callee.desc with | .structGet .. => true | _ => false
  if ownsCallee env callee && !viaDispatcher then
    let call ← elabCall env h i callee args
    let .call callee' args' := call.desc | fail i.info "a tail call needs a call"
    checkTail h i.info call.info.cells
    return .mk (.tailCall callee' args') ⟨#[], i.info⟩ i.hints
  else
    let call ← h.elabInstr (.mk (.call callee args) i.info i.hints)
    let .call callee' args' := call.desc
      | fail i.info "`become` cannot apply to a stack-switching operation."
    checkTail h i.info call.info.cells
    return .mk (.tailCall callee' args') ⟨call.info.cells, i.info⟩ i.hints

/-- The calls lane's entry: a `call` whose callee this lane owns (`ownsCallee`), every
`tailCall`, a bare `path` and a stray `labelled`. Any other instruction, including a
call whose callee is a `v128::` intrinsic, `atomic::fence` or a continuation
constructor, is not this lane's (`none`). The dispatcher must try this lane after the
memory, SIMD, numeric-method, gc and handlers hooks. -/
def elab? (i : Instr Loc) : Option (ElabM TypedInstr) :=
  match i.desc with
  | .call f args => if ownsCallee env f then some (elabCall env h i f args) else none
  | .tailCall f args => some (elabTailCall env h i f args)
  | .path ns name =>
    some (fail i.info s!"The qualified name `{ns.desc}::{name.desc}` can only be used as a \
      function call.")
  | .labelled _ _ => some (fail i.info labelledMessage)
  | _ => none

end Elab

/-- The calls lane (`ElabLane`), given each function's reference type (type name and
exactness, `register_function`): the module driver supplies it, since `ModuleEnv` does
not record it. Everything else comes from `ModuleEnv` (`envOf`). A function name read as
a value, which the dispatcher offers to the lanes, is elaborated by `elabFuncRef`. -/
def laneWith (funcRefs : List (String × String × Bool)) : ElabLane where
  name := "calls"
  run h i := do
    let env := { envOf (← read) with funcRefs }
    match i.desc with
    | .get x => match ← resolveVariable x with
      | .func _ => some <$> elabFuncRef env i x
      | _ => pure none
    | _ => match elab? env h i with
      | some k => some <$> k
      | none => pure none

/-- The calls lane without function reference types: a function used as a value is
reported. -/
def lane : ElabLane := laneWith []

end Silmaril.Wasm.Wax.Full.Elab.Calls
