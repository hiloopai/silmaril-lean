module

public import Silmaril.Wasm.Wax.Full.Elab.Calls.Defs

@[expose] public section

/-! # Elaborating the handlers lane: exceptions and stack switching

`type_exception`, `type_stack_switching`, the `try` cases of `type_block_construct`,
`check_trytable_catches`, `type_trycatch_arms`, `type_try_catches` and
`check_resume_handlers` of `src/lib-wax/typing.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

The lane owns these constructs:

| Surface | Parsed node | Typed node |
| --- | --- | --- |
| `throw t(a, …)` | `throw` | `throw` |
| `throw_ref e` | `throwRef` | `throwRef` |
| `try T { … } catch [t -> 'l, t & -> 'l, _ -> 'l, _ & -> 'l]` | `tryTable` | `tryTable` |
| `try T { … } catch { t => { … } t & => { … } _ => { … } }` | `tryCatch` | `tryCatch`, with each arm's entry types filled |
| `try_legacy T { … } catch { t => { … } _ => { … } }` | `try_` | `try_` |
| `suspend t(a, …)` | `suspend` | `suspend` |
| `c.resume(a, …)`, `c.resume_throw(t(a, …))`, `c.resume_throw_ref(e)` | `call (structGet c m) …` | `resume`, `resumeThrow`, `resumeThrowRef` |
| `… on [t -> 'l, t -> switch]` | `on (call …) hs` | the resume node, with the handlers |
| `c.switch(a, …, tag: t)` | `call (structGet c switch) …` | `switch` |
| `k::new(f)`, `k::bind(a, …, c)` | `call (path k new/bind) …` | `contNew`, `contBind` |
| `e as &k` (a continuation-hierarchy target) | `cast e (valtype &k)` | the operand alone, typed `&k` (`contAscription?`) |

The dedicated nodes (`contNew`, …, `switch`) are also accepted as parsed input. Upstream
receives them when it re-types a decompiled module.

The method receiver supplies the continuation type immediate. As in upstream, local
initialization follows Wasm stack order, with the receiver after the value arguments.
A `tryCatch` keeps the source entry types of each arm in the arm
(`TryCatchArm.types`); the lowering builds its block ladder from them.

## Interfaces

* `Env`: the tags and continuation types. They belong in `ModuleEnv`, which is filled by
  the module lane. Until they are there the lane takes them as an argument.
* `Hooks`: the dispatcher's callback for sub-instructions.
* `elab?`: `some` for exactly the instructions above. The resume and switch method forms
  and the `k::` constructors are `call` nodes, so the calls lane must offer them to `elab?`
  first. Upstream hands a method call to the struct-field path when the receiver is a struct
  with a field of that name (`method_is_struct_field`). That check is the gc lane's to make
  before it calls `elab?`.
* `withLabel`, `branchTarget` and `elabSeq` work on the control lane's `LabelInfo` and
  `reachable`. They take the dispatcher callback, so a handler body can contain any lane's
  instructions.

## Running without the gc lane (isolation only)

In production (`Elab.configWith`) reference subtyping comes from the gc lane through
`Hooks.refs` (`RefOps.sub`), so every reference check is decided. A configuration without
`RefOps` and without `Env.sharedRefSub` (the lane's isolated tests) falls back to the
lane's own relation, which decides the abstract heap types and the continuation types and
reports subtyping between two different declared types as not elaborated (gc lane). That
is a property of the isolated configuration, not a gap of the production pipeline.

**Block parameters.** A `try_table` or legacy `try` with parameters (`x; try (i32) -> i32
{ _ + 1; } catch […]`) takes its arguments off the stack, as a parameterized `do` does
(`Elab.seqWith`, `takeArgs`), and its body starts with them, where its holes can take
them (`Hooks.elabSeqFrom`). A legacy handler starts with its tag's payload only. With
parameters, omitted results mean no results: upstream does not infer them. Upstream
rejects parameters on the structured `try` everywhere, and so does the lane.

An omitted result on a parameterless `try_table`, legacy `try` and structured `try` is inferred
(`trytable_inference`, `try_inference`, `trycatch_inference`) with the control lane's
primitives. The label collects what branches and catches deliver, and `joinExits` joins
those with every reachable completion: the body's, each handler's for a legacy `try`, and
the last arm's for a structured `try`. In check position the expected type is used
instead (`checked`). The upstream decompiler relies on inference: it writes
`'h: do { try { … } catch [t -> 'h] … }` and `try_legacy { … } catch { … }` without result
types.

Reachability is the control lane's `State.reachable`. `throw` and `throw_ref` clear it,
and as stack-polymorphic instructions (`Elab.stackPolymorphic`) they restart the frame's
stack on a polymorphic base: the values pushed after them are still stacked, and at the
block's end they are checked against the suffix of its results (`checkStackEnd`, after
`Elab.checkEnd`). A `try`'s end is reachable when its body or one of its handlers
completes, or when a branch takes its label. A catch that targets a block whose result is still being inferred
contributes its values to that block's `collected` exits, as a `br` does.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Handlers

/-- A declared continuation type `type k = cont ft;`: the name of `ft` and its signature. -/
structure ContInfo where
  func : String
  sig : FuncSig
  deriving Inhabited

/-- What the lane reads beyond `ModuleEnv`. -/
structure Env where
  /-- Tag signatures, as written. -/
  tags : List (String × FuncSig) := []
  /-- Declared continuation types. -/
  conts : List (String × ContInfo) := []
  /-- `-X custom-descriptors`. Under it, `cont.new` and `cont.bind` yield exact references. -/
  customDescriptors : Bool := false
  /-- The shared reference subtyping (the gc lane's `TypeTable.refSub`, `ref_subtype`).
  When it is absent, the lane decides only what `refSub` below decides and reports the
  rest as a gc-lane gap. -/
  sharedRefSub : Option (RefType → RefType → Bool) := none
  /-- The dispatcher's `RefOps.sub` (lane interface v2), asked first when present. -/
  refsSub : Option (Loc → IValType → IValType → ElabM (Option Bool)) := none
  deriving Inhabited

/-- The tag and continuation-type tables, read from the module environment: each tag's
signature as written, and each declared `type k = cont ft;` with the function type of `ft`
(`lookup_cont_inner`, `lookup_func_type`). -/
def Env.ofModule (m : ModuleEnv) (customDescriptors : Bool := false)
    (sharedRefSub : Option (RefType → RefType → Bool) := none) : Env where
  tags := m.tags.map fun (n, ft) => (n, ⟨ft.params.map (·.desc.2), ft.results⟩)
  conts := m.types.filterMap fun (n, st) => match st.typ with
    | .cont f => match m.types.lookup f.desc with
      | some ⟨.func ft, _, _, _, _⟩ => some (n, ⟨f.desc, ⟨ft.params.map (·.desc.2), ft.results⟩⟩)
      | _ => none
    | _ => none
  customDescriptors
  sharedRefSub

/-! ## Types -/

/-- The abstract heap types, and the hierarchy each one belongs to. -/
def absSub : HeapType → HeapType → Bool
  | .none, .none | .none, .i31 | .none, .struct | .none, .array | .none, .eq | .none, .any => true
  | .i31, .i31 | .i31, .eq | .i31, .any => true
  | .struct, .struct | .struct, .eq | .struct, .any => true
  | .array, .array | .array, .eq | .array, .any => true
  | .eq, .eq | .eq, .any | .any, .any => true
  | .noFunc, .noFunc | .noFunc, .func | .func, .func => true
  | .noExtern, .noExtern | .noExtern, .extern | .extern, .extern => true
  | .noExn, .noExn | .noExn, .exn | .exn, .exn => true
  | .noCont, .noCont | .noCont, .cont | .cont, .cont => true
  | _, _ => false

/-- Whether a heap type is a declared type use. -/
def declared? : HeapType → Option String
  | .type_ x | .exact x => some x.desc
  | _ => none

/-- Heap subtyping as far as it does not need declared supertypes. `none` means that the
answer needs the gc lane's type table. Continuation types sit only below `cont`, and
`nocont` sits below them. -/
def heapSub (isCont : String → Bool) (a b : HeapType) : Option Bool :=
  match a, b with
  | .type_ x, .type_ y => if x.desc == y.desc then some true else none
  | .exact x, .exact y => some (x.desc == y.desc)
  | .exact x, .type_ y => if x.desc == y.desc then some true else none
  | .type_ x, .exact y => if x.desc == y.desc then some false else none
  | a, b => match declared? a, declared? b with
    | some x, none => if isCont x then some (b == HeapType.cont) else none
    | none, some y => if isCont y then some (a == HeapType.noCont) else none
    | _, _ => some (absSub a b)

/-- `&a ≤ &b`. -/
def refSub (isCont : String → Bool) (a b : RefType) : Option Bool :=
  if a.nullable && !b.nullable then some false else heapSub isCont a.typ b.typ

def showHeap : HeapType → String
  | .func => "func" | .noFunc => "nofunc" | .exn => "exn" | .noExn => "noexn"
  | .cont => "cont" | .noCont => "nocont" | .extern => "extern" | .noExtern => "noextern"
  | .any => "any" | .eq => "eq" | .i31 => "i31" | .struct => "struct" | .array => "array"
  | .none => "none" | .type_ x => x.desc | .exact x => "!" ++ x.desc

def showVal : ValType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64" | .v128 => "v128"
  | .ref r => (if r.nullable then "&?" else "&") ++ showHeap r.typ
  | .alias a => a.desc

/-- The tag table lookup. -/
def tagSig (env : Env) (t : Ident) : ElabM FuncSig :=
  match env.tags.lookup t.desc with
  | some s => pure s
  | none => fail t.loc s!"The tag '{t.desc}' is not bound."

/-- A declared continuation type. -/
def contInfo (env : Env) (k : Ident) : ElabM ContInfo :=
  match env.conts.lookup k.desc with
  | some s => pure s
  | none => fail k.loc s!"The type '{k.desc}' is not a declared continuation type."

def isCont (env : Env) (x : String) : Bool := (env.conts.lookup x).isSome

def resolveAll (loc : Loc) (ts : List ValType) : ElabM (Array IValType) :=
  ts.toArray.mapM (resolveValType loc)

/-- `val_subtype` on resolved value types. -/
def valSub (env : Env) (loc : Loc) (a b : IValType) : ElabM Bool :=
  match a.typ, b.typ with
  | .ref ra, .ref rb => do
    if let some q := env.refsSub then
      if let some r ← q loc a b then return r
    match env.sharedRefSub, refSub (isCont env) ra rb with
    | some f, _ => pure (f ra rb)
    | none, some r => pure r
    | none, none => fail loc s!"subtyping `{showVal a.typ} ≤ {showVal b.typ}` between declared types is not elaborated yet (gc lane)"
  | .ref _, _ | _, .ref _ => pure false
  | x, y => pure (x == y)

/-- `check_subtype`: a value's cell is accepted at `expected`. A settled reference goes
through `valSub`; everything else (flexible literals, `null`, numbers) goes through the
shared `check`. -/
def checkSub (env : Env) (loc : Loc) (c : Cell) (expected : IValType) : ElabM Unit := do
  match ← getT c with
  | .valtype t =>
    match t.typ, expected.typ with
    | _, _ =>
      unless ← valSub env loc t expected do
        fail loc s!"This expression has type '{showVal t.typ}' but is expected to have type '{showVal expected.typ}'."
  | _ => check loc c expected

/-- `check_operands`: the flattened values of the operands against the expected types. -/
def checkOperands (env : Env) (loc : Loc) (ops : List TypedInstr) (expected : Array IValType) :
    ElabM Unit := do
  let provided := ops.flatMap fun o => o.info.cells.toList.map (·, o.info.loc)
  unless provided.length == expected.size do
    fail loc s!"This instruction expects {expected.size} operand(s) but {provided.length} was/were provided."
  for ((c, l), e) in provided.zip expected.toList do
    checkSub env l c e

def freshAll (ts : Array IValType) : ElabM (Array Cell) := ts.mapM fun t => fresh (.valtype t)

def nullableRef (x : Ident) : IValType := ⟨.ref ⟨true, .type_ x⟩, none⟩
def exnRef : IValType := ⟨.ref ⟨false, .exn⟩, none⟩
def nullExnRef : IValType := ⟨.ref ⟨true, .exn⟩, none⟩

/-! ## Labels and blocks (lane interface v2: `Elab.withLabel`, `findLabel`, `seqWith`) -/

/-- Run `k` with `label` in scope, branching to it with values of `types`; returns whether
a branch took the label. -/
def withDeclaredLabel {α : Type} (label : Option Label) (types : Array IValType) (k : ElabM α) :
    ElabM (α × Bool) := do
  let (r, info) ← Elab.withLabel (label.map (·.desc)) (some (← freshAll types)) k
  return (r, info.taken)

/-- `branch_target`: the declared types a branch to `l` carries; the label is marked
taken. A label whose types are still being inferred cannot be read. -/
def branchTarget (l : Label) : ElabM (Array IValType) := do
  let k ← findLabel l
  let info := (← get).labels[k]!
  let some cells := info.targets
    | fail l.loc s!"the type of label '{l.desc}' is still being inferred; annotate its block"
  modify fun s => { s with labels := s.labels.set k { info with taken := true } }
  cells.mapM fun c => do
    match ← getT c with
    | .valtype t => pure t
    | _ => fail l.loc s!"the type of label '{l.desc}' is not settled"

/-- A block body entered with `params` on the stack: the typed statements, the values at
the end (the entry values first), and whether the end is reachable. -/
def elabSeqOpen (h : Elab.Hooks) (params : Array IValType) (body : List (Instr Loc)) :
    ElabM (List TypedInstr × Array Cell × Bool) := do
  let entry ← freshAll params
  -- The statements' holes `_` can take the entry values (`Hooks.elabSeqFrom`).
  h.elabSeqFrom entry none body

/-- The values left at a block's end against its results. -/
def checkStack (env : Env) (loc : Loc) (stack : Array Cell) (results : Array IValType)
    (overflow : String := "This value remains on the stack.") : ElabM Unit := do
  if stack.size > results.size then fail loc overflow
  if stack.size < results.size then
    fail loc s!"Expecting {results.size} returned value(s) from the stack, but there are {stack.size}."
  for (c, r) in stack.toList.zip results.toList do
    checkSub env loc c r

/-- `checkStack` at a block's end (`Elab.checkEnd`): at a reachable end the values are
exactly the results; after a stack-polymorphic instruction they need only match the
results' suffix, and may not outnumber them. -/
def checkStackEnd (env : Env) (loc : Loc) (reach : Bool) (stack : Array Cell)
    (results : Array IValType) (overflow : String := "This value remains on the stack.") :
    ElabM Unit := do
  if reach then checkStack env loc stack results overflow
  else
    if stack.size > results.size then fail loc overflow
    for (c, r) in stack.toList.zip (results.toList.drop (results.size - stack.size)) do
      checkSub env loc c r

/-- A nested block construct without parameters (`do`, `loop`, `if`, `try_table`, legacy
`try`, structured `try`). The same constructors as `Control.nestedBlock` (the control lane's
trailing rule), duplicated here because this lane does not import the control lane. -/
def nestedTrailingBlock : InstrDesc Loc → Bool
  | .block _ typ _ | .loop _ typ _ | .if_ _ typ .. | .tryTable _ typ .. | .try_ _ typ ..
  | .tryCatch _ typ .. => typ.params.isEmpty
  | _ => false

/-- In check position (`settle`), a body's trailing nested block synthesizes
(`block_keep_bool`): its result cells, and only those, take their natural types
(`resolveOmitted`, as a binding settles them) before the end check. `out` is the body's
typed statements, one per statement of `body` (`Elab.seqWith` pushes one typed instruction
per statement, in order), so its last is the trailing block and its cells are that block's
results. They are its own: a block without parameters takes nothing off the frame
(`blockParams`), and a hole inside it binds in its own sequence (`holeEvents.children` gives
a block body no children). A result cell it shares with a value delivered to an enclosing
label (`br_if 'l (1, k)` left on the stack) was checked there when delivered, so settling
it then changes nothing. A settled value type is unchanged (`resolveOmitted`). -/
def settleTrailing (settle : Bool) (loc : Loc) (body : List (Instr Loc))
    (out : List TypedInstr) : ElabM Unit := do
  if settle && (body.getLast?.map (nestedTrailingBlock ·.desc)).getD false then
    for c in (out.getLast?.map (·.info.cells)).getD #[] do
      let _ ← resolveOmitted loc c

/-- The body of a block that completes with `results` (upstream `block`), with the label
pushed by the caller. As in the control lane (`Elab.seqWith`), the values at a reachable
end are exactly the results, and those pushed after a stack-polymorphic instruction match
their suffix (`checkStackEnd`). Returns whether the end is reachable. With `settle`, a trailing nested block's values
take their natural types first (`settleTrailing`). -/
def elabSeq (env : Env) (h : Elab.Hooks) (loc : Loc) (params results : Array IValType)
    (body : List (Instr Loc)) (overflow : String := "This value remains on the stack.")
    (settle : Bool := false) : ElabM (List TypedInstr × Bool) := do
  let (out, stack, reach) ← elabSeqOpen h params body
  settleTrailing settle loc body out
  checkStackEnd env loc reach stack results overflow
  return (out, reach)

def setReachable (b : Bool) : ElabM Unit := modify fun s => { s with reachable := b }

/-! ## Exceptions -/

/-- The payload of a caught or thrown tag, which must have no results. -/
def exnPayload (env : Env) (t : Ident) : ElabM (List ValType) := do
  let s ← tagSig env t
  unless s.results.isEmpty do fail t.loc "An exception tag cannot have result values."
  return s.params

/-- One `catch` of a `try_table`: the values it delivers against its target label. -/
def checkCatch (env : Env) (provided : Array IValType) (l : Label) : ElabM Unit := do
  let k ← findLabel l
  let info := (← get).labels[k]!
  let none := info.targets
    | checkDeclared (← branchTarget l)
  -- An inferring block collects the delivered values, as a branch to it does.
  let cells ← freshAll provided
  modify fun s => { s with labels := s.labels.set k { info with collected := cells :: info.collected, taken := true } }
where
  checkDeclared (params : Array IValType) : ElabM Unit := do
    unless provided.size == params.size do
      fail l.loc s!"This instruction provides {provided.size} value(s) but {params.size} was/were expected."
    for (p, e) in provided.toList.zip params.toList do
      unless ← valSub env l.loc p e do
        fail l.loc s!"Catching this exception provides a value of type '{showVal p.typ}' but the handler's branch target expects '{showVal e.typ}'."

/-- `check_trytable_catches`, in the scope outside the `try`. -/
def checkCatches (env : Env) (catches : List Catch) : ElabM Unit :=
  catches.forM fun
    | .catch t l => do checkCatch env (← resolveAll t.loc (← exnPayload env t)) l
    | .catchRef t l => do checkCatch env ((← resolveAll t.loc (← exnPayload env t)).push exnRef) l
    | .catchAll l => checkCatch env #[] l
    | .catchAllRef l => checkCatch env #[exnRef] l

/-- The entry stack of a structured `try` arm, as written: the payload, then `&exn` for a
`&` arm. -/
def armEntry (env : Env) : TryCatchArm Loc → ElabM (List ValType)
  | .mk tag ref _ _ => do
    let payload ← match tag with
      | some t => exnPayload env t
      | none => pure []
    return if ref then payload ++ [.ref ⟨false, .exn⟩] else payload

/-- The structured `try` takes no block parameters: upstream rejects them in every
position (it types the structured `try` as an expression). -/
def structuredNoParams (loc : Loc) (typ : FuncType) : ElabM Unit :=
  unless typ.params.isEmpty do
    fail loc "A block, loop or if used as an expression cannot take parameters."

/-- The body of a `try_table` or legacy `try` entered with its block parameters
(`entry`, from `takeArgs`) on the stack, which its holes can take: the typed statements,
and whether the end is reachable. The values at the end are checked against `results`
(`checkStackEnd`: exactly at a reachable end, their suffix after a stack-polymorphic
instruction). -/
def elabSeqEntry (env : Env) (h : Elab.Hooks) (loc : Loc) (entry : Array Cell)
    (results : Array IValType) (body : List (Instr Loc)) (settle : Bool := false) :
    ElabM (List TypedInstr × Bool) := do
  let (out, stack, reach) ← h.elabSeqFrom entry none body
  settleTrailing settle loc body out
  checkStackEnd env loc reach stack results
  return (out, reach)

/-! ## Stack switching -/

/-- `cont_operand_type`: the declared continuation type of a receiver. -/
def contOperandType (env : Env) (e : TypedInstr) : ElabM Ident := do
  let loc := e.info.loc
  let c ← match e.info.cells.toList with
    | [c] => pure c
    | _ => fail loc "This expression should be a reference to a declared continuation type."
  match ← getT c with
  | .valtype ⟨.ref ⟨_, .type_ ct⟩, _⟩ | .valtype ⟨.ref ⟨_, .exact ct⟩, _⟩ =>
    if isCont env ct.desc then pure ct
    else fail loc "This expression should be a reference to a declared continuation type."
  | .valtype ⟨.ref ⟨_, .cont⟩, _⟩ | .valtype ⟨.ref ⟨_, .noCont⟩, _⟩ =>
    fail loc "The continuation type cannot be resolved from this expression. Give the value a declared continuation type where it is introduced (a parameter, local or block-result annotation): a continuation reference cannot be narrowed by a cast."
  | .unknown | .unknownRef => fail loc "The type of this operand is unknown."
  | _ => fail loc "This expression should be a reference to a declared continuation type."

def mismatch {α : Type} (loc : Loc) (descr : String) : ElabM α :=
  fail loc s!"Type mismatch in this stack switching instruction: {descr}."

/-- Pointwise subtyping of two type lists of the same length. -/
def allSub (env : Env) (loc : Loc) (a b : Array IValType) : ElabM Bool := do
  if a.size != b.size then return false
  for (x, y) in a.toList.zip b.toList do
    unless ← valSub env loc x y do return false
  return true

/-- `functype_matches f g`: `f ≤ g`, contravariant in the parameters. -/
def funcSub (env : Env) (loc : Loc) (fp fr gp gr : Array IValType) : ElabM Bool := do
  return (← allSub env loc gp fp) && (← allSub env loc fr gr)

/-- The function signature of a continuation reference type, if it is one. -/
def contFunc? (env : Env) : ValType → Option ContInfo
  | .ref ⟨_, .type_ x⟩ | .ref ⟨_, .exact x⟩ => env.conts.lookup x.desc
  | _ => none

/-- `check_resume_handlers`: `result_types` are the resumed continuation's results. -/
def checkResumeHandlers (env : Env) (resultTypes : Array IValType) (hs : List OnClause) :
    ElabM Unit :=
  hs.forM fun
    | .onLabel tag l => do
      let ts ← tagSig env tag
      let ts3 ← resolveAll tag.loc ts.params
      let ts4 ← resolveAll tag.loc ts.results
      let ts' ← branchTarget l
      let bad : ElabM Unit := mismatch l.loc
        "this handler must take the tag's parameters followed by a continuation of the remaining result type"
      if ts'.size != ts3.size + 1 then bad else
      unless ← allSub env l.loc ts3 (ts'.extract 0 ts3.size) do bad
      match contFunc? env ts'[ts3.size]!.typ with
      | none => bad
      | some ci =>
        let fp ← resolveAll l.loc ci.sig.params
        let fr ← resolveAll l.loc ci.sig.results
        unless ← funcSub env l.loc ts4 resultTypes fp fr do bad
    | .onSwitch tag => do
      let ts ← tagSig env tag
      unless ts.params.isEmpty do
        mismatch tag.loc "the tag of a 'switch' handler must take no parameters"
      let tr ← resolveAll tag.loc ts.results
      unless (← allSub env tag.loc tr resultTypes) && (← allSub env tag.loc resultTypes tr) do
        mismatch tag.loc "the results of a 'switch' handler's tag must match the resumed continuation's results"

/-- The resumed continuation's parameters and results. -/
def contSig (env : Env) (loc : Loc) (ct : Ident) : ElabM (Array IValType × Array IValType) := do
  let ci ← contInfo env ct
  return (← resolveAll loc ci.sig.params, ← resolveAll loc ci.sig.results)

/-- The result of `cont.new` and `cont.bind`: exact under custom descriptors. -/
def contResult (env : Env) (ct : Ident) : IValType :=
  ⟨.ref ⟨false, if env.customDescriptors then .exact ct else .type_ ct⟩, none⟩

section Finish
variable (env : Env) (loc : Loc) (hints : Hints)

def mkT (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr := .mk d ⟨cells, loc⟩ hints

/-- `finish_cont_new`. -/
def finishContNew (ct : Ident) (f : TypedInstr) : ElabM TypedInstr := do
  let ci ← contInfo env ct
  checkSub env f.info.loc (← one f) ⟨.ref ⟨true, .type_ ⟨ci.func, ct.loc⟩⟩, none⟩
  return mkT loc hints (.contNew ct f) #[← fresh (.valtype (contResult env ct))]

/-- `finish_cont_bind`. -/
def finishContBind (src dst : Ident) (ops : List TypedInstr) : ElabM TypedInstr := do
  let (sp, sr) ← contSig env loc src
  let (dp, dr) ← contSig env loc dst
  if sp.size < dp.size then
    mismatch loc "the resulting continuation takes more parameters than the original one"
  let np := sp.size - dp.size
  unless ← funcSub env loc (sp.extract np sp.size) sr dp dr do
    mismatch loc "the bound parameters and results do not match between the two continuation types"
  checkOperands env loc ops ((sp.extract 0 np).push (nullableRef src))
  return mkT loc hints (.contBind src dst ops) #[← fresh (.valtype (contResult env dst))]

/-- `finish_resume`. -/
def finishResume (ct : Ident) (hs : List OnClause) (ops : List TypedInstr) : ElabM TypedInstr := do
  let (ps, rs) ← contSig env loc ct
  checkOperands env loc ops (ps.push (nullableRef ct))
  checkResumeHandlers env rs hs
  return mkT loc hints (.resume ct hs ops) (← freshAll rs)

/-- `finish_resume_throw`. -/
def finishResumeThrow (ct tag : Ident) (hs : List OnClause) (ops : List TypedInstr) :
    ElabM TypedInstr := do
  let (_, rs) ← contSig env loc ct
  let tp ← resolveAll tag.loc (← tagSig env tag).params
  checkOperands env loc ops (tp.push (nullableRef ct))
  checkResumeHandlers env rs hs
  return mkT loc hints (.resumeThrow ct tag hs ops) (← freshAll rs)

/-- `finish_resume_throw_ref`. -/
def finishResumeThrowRef (ct : Ident) (hs : List OnClause) (ops : List TypedInstr) :
    ElabM TypedInstr := do
  let (_, rs) ← contSig env loc ct
  checkOperands env loc ops #[nullExnRef, nullableRef ct]
  checkResumeHandlers env rs hs
  return mkT loc hints (.resumeThrowRef ct hs ops) (← freshAll rs)

/-- `finish_switch`. The result is the parameters of the continuation type that `ct`'s
last parameter refers to. -/
def finishSwitch (ct tag : Ident) (ops : List TypedInstr) : ElabM TypedInstr := do
  let ci ← contInfo env ct
  let (ps, rs) ← contSig env loc ct
  let np := ps.size
  if np ≥ 1 then checkOperands env loc ops ((ps.extract 0 (np - 1)).push (nullableRef ct))
  let inner ← match ci.sig.params.getLast? >>= contFunc? env with
    | some i => pure i
    | none => mismatch loc "the continuation's last parameter must itself be a continuation type"
  let ip ← resolveAll loc inner.sig.params
  let ir ← resolveAll loc inner.sig.results
  let ts ← tagSig env tag
  let tr ← resolveAll tag.loc ts.results
  unless ts.params.isEmpty && (← allSub env loc rs tr) && (← allSub env loc tr ir) do
    mismatch loc "the 'switch' tag must take no parameters and its results must match the two continuation types"
  return mkT loc hints (.switch ct tag ops) (← freshAll ip)

end Finish

/-- `annotate_omitted_block`: a block-construct operand with omitted results takes `t` as
its declared result; anything else is unchanged. -/
def annotateOmitted (t : IValType) (a : Instr Loc) : Instr Loc :=
  let fill (typ : FuncType) : FuncType :=
    if typ.results.isEmpty then { typ with results := [t.toValType] } else typ
  let desc : InstrDesc Loc := match a.desc with
    | .block l typ b => .block l (fill typ) b
    | .loop l typ b => .loop l (fill typ) b
    | .tryTable l typ cs b => .tryTable l (fill typ) cs b
    | .try_ l typ b cs ca => .try_ l (fill typ) b cs ca
    | .tryCatch l typ b arms => .tryCatch l (fill typ) b arms
    | .if_ l typ c th el => .if_ l (fill typ) c th el
    | d => d
  .mk desc a.info a.hints

/-- `annotate_omitted_blocks`: elaborate the operands, a block-construct operand with
omitted results first taking the type its consumer expects as its declared result
(`annotateOmitted`), when the expected types are known and their count matches. The
operand is then elaborated as written, not in check position: upstream fills the result
and synthesizes the annotated block, so its trailing statement, a nested block included,
is checked against that result. The consumer checks the operands' values (`finishResume`,
`finishContBind`, `checkOperands`). Upstream does this for `suspend`, the resume family,
`switch` and `k::bind`, and not for `throw`. -/
def elabOperands (h : Elab.Hooks) (args : List (Instr Loc)) (srcs : Option (Array IValType)) :
    ElabM (List TypedInstr) :=
  match srcs with
  | some ts =>
    if ts.size == args.length then
      (args.zip ts.toList).mapM fun (a, t) => h.elabInstr (annotateOmitted t a)
    else args.mapM h.elabInstr
  | none => args.mapM h.elabInstr

/-- The expected types of a stack-switching call's value operands
(`cont_operand_source_types`), or `none` when they cannot be resolved. -/
def contOperandSources (env : Env) (meth : String) (tag : Option Ident) (ct : Ident) :
    ElabM (Option (Array IValType)) := do
  match meth with
  | "resume_throw_ref" => return some #[nullExnRef]
  | "resume_throw" => match tag.bind (env.tags.lookup ·.desc) with
    | some s => return some (← resolveAll ct.loc s.params)
    | none => return none
  | "resume" => match env.conts.lookup ct.desc with
    | some ci => return some (← resolveAll ct.loc ci.sig.params)
    | none => return none
  | "switch" => match env.conts.lookup ct.desc with
    | some ci => return some (← resolveAll ct.loc ci.sig.params.dropLast)
    | none => return none
  | _ => return none

/-- The receiver forms of the resume family and `switch` (`type_cont_method_call`). The
receiver's type guides omitted block results. Its reads can use locals initialized by
the value arguments, and its writes take effect after them. -/
def elabContMethod (env : Env) (h : Elab.Hooks) (i : Instr Loc) (handlers : List OnClause)
    (recv : Instr Loc) (meth : Ident) (args : List (Instr Loc)) : ElabM TypedInstr := do
  let (tag, args) ← match meth.desc with
    | "switch" =>
      let isTag : Instr Loc → Option Ident
        | .mk (.labelled ⟨"tag", _⟩ (.mk (.get t) _ _)) _ _ => some t
        | _ => none
      match args.filterMap isTag with
      | [t] => pure (some t, args.filter fun a => (isTag a).isNone)
      | _ :: d :: _ => fail d.loc "The argument label 'tag' is given twice."
      | [] => fail meth.loc "A switch names its enabling tag as a labelled immediate, e.g. c.switch(x, tag: t)."
    | "resume_throw" =>
      match args with
      | [.mk (.call (.mk (.get t) _ _) payload) _ _] => pure (some t, payload)
      | _ => fail meth.loc "resume_throw raises a tag applied to its payload, e.g. c.resume_throw(exc(x))."
    | _ => pure (none, args)
  let (recv', (ct, args')) ←
    Calls.trailingOperand i.info (h.elabInstr recv) (contOperandType env) fun ct => do
      let args' ← elabOperands h args (← contOperandSources env meth.desc tag ct)
      return (ct, args')
  let ops := args' ++ [recv']
  match meth.desc, tag with
  | "resume", _ => finishResume env i.info i.hints ct handlers ops
  | "resume_throw", some t => finishResumeThrow env i.info i.hints ct t handlers ops
  | "resume_throw_ref", _ => finishResumeThrowRef env i.info i.hints ct handlers ops
  | "switch", some t => finishSwitch env i.info i.hints ct t ops
  | _, _ => fail meth.loc s!"There is no continuation method '{meth.desc}'."

/-- The `k::new(f)` and `k::bind(a, …, c)` constructors (`type_cont_construct_call`).
In a bind, `c` supplies the source signature but runs after the bound operands. -/
def elabContConstruct (env : Env) (h : Elab.Hooks) (i : Instr Loc) (callee : Loc) (ns name : Ident)
    (args : List (Instr Loc)) : ElabM TypedInstr := do
  match name.desc, args.reverse with
  | "bind", c :: revBound => do
    let (c', (src, bound')) ←
      Calls.trailingOperand i.info (h.elabInstr c) (contOperandType env) fun src => do
        -- `bind_bound_types` gives the leading parameters of `src` that `ns` binds away.
        let srcs ← match env.conts.lookup src.desc, env.conts.lookup ns.desc with
          | some s, some d =>
            if d.sig.params.length ≤ s.sig.params.length then
              let n := s.sig.params.length - d.sig.params.length
              pure (some (← resolveAll src.loc (s.sig.params.take n)))
            else pure none
          | _, _ => pure none
        let bound' ← elabOperands h revBound.reverse srcs
        return (src, bound')
    finishContBind env i.info i.hints src ns (bound' ++ [c'])
  | "new", [f] => do finishContNew env i.info i.hints ns (← h.elabInstr f)
  | "new", _ => fail callee s!"This instruction expects 1 operand(s) but {args.length} was/were provided."
  | "bind", [] => fail callee "This instruction expects 1 operand(s) but 0 was/were provided."
  | _, _ => fail callee s!"There is no '{ns.desc}::{name.desc}' intrinsic."

/-- The resume-family method names that accept an `on` clause. -/
def resumeMethods : List String := ["resume", "resume_throw", "resume_throw_ref"]

/-! ## `try` with declared results

The three `try` encodings with declared results, shared by the lane (`settle := false`)
and its check mode (`checked`, `settle := true`). With `settle`, a trailing nested block of
the body or of a handler or arm synthesizes (`settleTrailing`), as upstream's
`check_instruction` types them (`block_keep_bool`, handlers against the inferring cell). -/

/-- `try_table` with declared results `typ.results`; `entry` are its block parameters. -/
def tryTableDeclared (env : Env) (h : Elab.Hooks) (i : Instr Loc) (label : Option Label)
    (typ : FuncType) (catches : List Catch) (blk : Located (List (Instr Loc)))
    (entry : Array Cell) (settle : Bool) : ElabM TypedInstr := do
  let loc := i.info
  let rs ← resolveAll loc typ.results
  let ((body, reach), taken) ← withDeclaredLabel label rs (elabSeqEntry env h blk.loc entry rs blk.desc settle)
  checkCatches env catches
  setReachable (reach || taken)
  return .mk (.tryTable label typ catches ⟨body, blk.loc⟩) ⟨← freshAll rs, loc⟩ i.hints

/-- Legacy `try` with declared results `typ.results`; `entry` are its block parameters. -/
def tryLegacyDeclared (env : Env) (h : Elab.Hooks) (i : Instr Loc) (label : Option Label)
    (typ : FuncType) (blk : Located (List (Instr Loc)))
    (catches : List (Ident × Located (List (Instr Loc))))
    (catchAll : Option (Located (List (Instr Loc)))) (entry : Array Cell) (settle : Bool) :
    ElabM TypedInstr := do
  let loc := i.info
  let rs ← resolveAll loc typ.results
  let ((body, reach), taken) ← withDeclaredLabel label rs (elabSeqEntry env h blk.loc entry rs blk.desc settle)
  let mut out := reach || taken
  let mut catches' := #[]
  for (tag, b) in catches do
    let ps ← resolveAll tag.loc (← exnPayload env tag)
    let ((b', r), t) ← withDeclaredLabel label rs (elabSeq env h b.loc ps rs b.desc (settle := settle))
    out := out || r || t
    catches' := catches'.push (tag, (⟨b', b.loc⟩ : Located (List TypedInstr)))
  let mut catchAll' := none
  if let some b := catchAll then
    let ((b', r), t) ← withDeclaredLabel label rs (elabSeq env h b.loc #[] rs b.desc (settle := settle))
    out := out || r || t
    catchAll' := some (⟨b', b.loc⟩ : Located (List TypedInstr))
  setReachable out
  return .mk (.try_ label typ ⟨body, blk.loc⟩ catches'.toList catchAll') ⟨← freshAll rs, loc⟩ i.hints

/-- Structured `try` with declared results `typ.results`; `entries` are its arms' entries
(`armEntry`). -/
def tryCatchDeclared (env : Env) (h : Elab.Hooks) (i : Instr Loc) (label : Option Label)
    (typ : FuncType) (blk : Located (List (Instr Loc))) (arms : List (TryCatchArm Loc))
    (entries : List (List ValType)) (settle : Bool) : ElabM TypedInstr := do
  let loc := i.info
  let rs ← resolveAll loc typ.results
  let ((body, reach), taken) ← withDeclaredLabel label rs (elabSeq env h blk.loc #[] rs blk.desc (settle := settle))
  -- The try's end is reached by the body's completion, a branch to its label, or the
  -- last arm's completion (each other arm completes into the next one's entry).
  let mut out := reach || taken
  let mut arms' := #[]
  for (arm, k) in arms.zipIdx do
    let .mk tag ref _ b := arm
    let entry := entries[k]!
    let params ← resolveAll b.loc entry
    let exits ← match entries[k + 1]? with
      | some e => resolveAll b.loc e
      | none => pure rs
    -- Only the last arm delivers the try's value; a non-final arm completes into the next
    -- arm's entry, whose known types upstream checks its trailing statement against
    -- (`type_trycatch_arms`), so it is not settled.
    let last := entries[k + 1]?.isNone
    let ((b', r), t) ← withDeclaredLabel label rs (elabSeq env h b.loc params exits b.desc (settle := settle && last))
    out := out || t || (r && k + 1 == arms.length)
    arms' := arms'.push (TryCatchArm.mk tag ref entry ⟨b', b.loc⟩)
  setReachable out
  return .mk (.tryCatch label typ ⟨body, blk.loc⟩ arms'.toList) ⟨← freshAll rs, loc⟩ i.hints

/-- The handlers lane of the dispatcher: `some` for the instructions it owns, `none`
otherwise. -/
def elab? (env : Env) (h : Elab.Hooks) (i : Instr Loc) : Option (ElabM TypedInstr) :=
  let loc := i.info
  let mk (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr := .mk d ⟨cells, loc⟩ i.hints
  match i.desc with
  | .throw tag args => some do
    let args' ← args.mapM h.elabInstr
    let ps ← resolveAll tag.loc (← exnPayload env tag)
    checkOperands env tag.loc args' ps
    setReachable false
    return mk (.throw tag args') #[]
  | .throwRef v => some do
    let v' ← h.elabInstr v
    checkSub env v.info (← one v') nullExnRef
    setReachable false
    return mk (.throwRef v') #[]
  | .tryTable label typ catches blk => some do
    -- Block parameters: the arguments the statement took off the stack (`takeArgs`).
    let entry ← takeArgs h loc typ
    -- With parameters, omitted results mean none (`(i32) { … }` is `(i32) -> ()`).
    if typ.results.isEmpty && typ.params.isEmpty then
      -- `trytable_inference`: the result joins the reachable fall-through and every
      -- branch to the label, as an unannotated `do` does (control lane).
      let ((body, stack, reach), info) ← Elab.withLabel (label.map (·.desc)) none do
        let r ← elabSeqOpen h #[] blk.desc
        -- The body's trailing nested block synthesizes at natural types (`settleTrailing`).
        settleTrailing true blk.loc blk.desc r.1
        pure r
      checkCatches env catches
      let res ← joinExits h loc (endExits reach stack ++ info.collected)
      setReachable (reach || info.taken)
      return mk (.tryTable label typ catches ⟨body, blk.loc⟩) res
    tryTableDeclared env h i label typ catches blk entry false
  | .try_ label typ blk catches catchAll => some do
    -- Block parameters enter the body only; each handler starts with its tag's payload.
    let entry ← takeArgs h loc typ
    if typ.results.isEmpty && typ.params.isEmpty then
      -- `try_inference`: the body and every handler are exits of the try.
      let (((body, catches', catchAll'), exits, out), info) ← Elab.withLabel (label.map (·.desc)) none do
        let (body, stack, reach) ← elabSeqOpen h #[] blk.desc
        -- The body's and each handler's trailing nested block synthesizes at natural types.
        settleTrailing true blk.loc blk.desc body
        let mut exits : List (Array Cell) := endExits reach stack
        let mut out := reach
        let mut catches' := #[]
        for (tag, b) in catches do
          let ps ← resolveAll tag.loc (← exnPayload env tag)
          let (b', st, r) ← elabSeqOpen h ps b.desc
          settleTrailing true b.loc b.desc b'
          exits := exits ++ endExits r st
          out := out || r
          catches' := catches'.push (tag, (⟨b', b.loc⟩ : Located (List TypedInstr)))
        let mut catchAll' := none
        if let some b := catchAll then
          let (b', st, r) ← elabSeqOpen h #[] b.desc
          settleTrailing true b.loc b.desc b'
          exits := exits ++ endExits r st
          out := out || r
          catchAll' := some (⟨b', b.loc⟩ : Located (List TypedInstr))
        return ((body, catches'.toList, catchAll'), exits, out)
      let res ← joinExits h loc (exits ++ info.collected)
      setReachable (out || info.taken)
      return mk (.try_ label typ ⟨body, blk.loc⟩ catches' catchAll') res
    tryLegacyDeclared env h i label typ blk catches catchAll entry false
  | .tryCatch label typ blk arms => some do
    structuredNoParams loc typ
    let entries ← arms.mapM (armEntry env)
    if typ.results.isEmpty then
      -- `trycatch_inference`: the result joins every value reaching the try's end, that is
      -- the body's completion (which branches to the join), the last arm's completion, and
      -- the branches to the try's label (the join). Every other arm still completes into
      -- the next arm's entry, which is known.
      let ((body, arms', exits, out), info) ← Elab.withLabel (label.map (·.desc)) none do
        let (body, st, reach) ← elabSeqOpen h #[] blk.desc
        -- The body's and each arm's trailing nested block synthesizes at natural types.
        settleTrailing true blk.loc blk.desc body
        let mut exits : List (Array Cell) := endExits reach st
        let mut out := reach
        let mut arms' := #[]
        for (arm, k) in arms.zipIdx do
          let .mk tag ref _ b := arm
          let entry := entries[k]!
          let params ← resolveAll b.loc entry
          let b' ← match entries[k + 1]? with
            -- A non-final arm completes into the next arm's entry, whose types are known:
            -- upstream checks its trailing statement against them (`type_trycatch_arms`), so
            -- it does not synthesize and is not settled.
            | some e => do
              let (b', _) ← elabSeq env h b.loc params (← resolveAll b.loc e) b.desc
              pure b'
            | none => do
              let (b', st', r) ← elabSeqOpen h params b.desc
              settleTrailing true b.loc b.desc b'
              exits := exits ++ endExits r st'
              out := out || r
              pure b'
          arms' := arms'.push (TryCatchArm.mk tag ref entry ⟨b', b.loc⟩)
        return (body, arms'.toList, exits, out)
      let res ← joinExits h loc (exits ++ info.collected)
      setReachable (out || info.taken)
      return mk (.tryCatch label typ ⟨body, blk.loc⟩ arms') res
    tryCatchDeclared env h i label typ blk arms entries false
  | .suspend tag args => some do
    let srcs ← match env.tags.lookup tag.desc with
      | some s => pure (some (← resolveAll tag.loc s.params))
      | none => pure none
    let args' ← elabOperands h args srcs
    let ts ← tagSig env tag
    checkOperands env loc args' (← resolveAll tag.loc ts.params)
    return mk (.suspend tag args') (← freshAll (← resolveAll tag.loc ts.results))
  | .contNew ct f => some do finishContNew env loc i.hints ct (← h.elabInstr f)
  | .contBind src dst args => some do finishContBind env loc i.hints src dst (← args.mapM h.elabInstr)
  | .resume ct hs args => some do finishResume env loc i.hints ct hs (← args.mapM h.elabInstr)
  | .resumeThrow ct tag hs args => some do
    finishResumeThrow env loc i.hints ct tag hs (← args.mapM h.elabInstr)
  | .resumeThrowRef ct hs args => some do
    finishResumeThrowRef env loc i.hints ct hs (← args.mapM h.elabInstr)
  | .switch ct tag args => some do finishSwitch env loc i.hints ct tag (← args.mapM h.elabInstr)
  | .on inner hs => some do
    match inner.desc with
    | .call (.mk (.structGet recv meth) _ _) args =>
      if resumeMethods.contains meth.desc then elabContMethod env h i hs recv meth args
      else fail loc "An on handler clause is only allowed on a resume, resume_throw or resume_throw_ref call."
    | _ => fail loc "An on handler clause is only allowed on a resume, resume_throw or resume_throw_ref call."
  | .call (.mk (.structGet recv meth) _ _) args =>
    if ("switch" :: resumeMethods).contains meth.desc then
      some (elabContMethod env h i [] recv meth args)
    else none
  | .call (.mk (.path ns name) cloc _) args =>
    if isCont env ns.desc then some (elabContConstruct env h i cloc ns name args) else none
  | _ => none

/-- Whether a heap type is in the continuation hierarchy (`is_cont_heaptype`). -/
def contHeap (env : Env) : HeapType → Bool
  | .cont | .noCont => true
  | .type_ x | .exact x => isCont env x.desc
  | _ => false

/-- `e as &k` for a target in the continuation hierarchy (upstream `type_cast`,
`cont_cast_target`). There is no runtime continuation cast, so it is a compile-time
ascription: accepted exactly when it is a provable no-op, that is when the operand's
static type is already a subtype of the target (identity or upcast), a `null` with a
nullable target, or a value whose type is not yet known. The result has the target type.
It is recorded as the operand alone, a one-element `sequence` typed at the target, which
is what it lowers to. `none` for any other cast, with the state untouched. -/
def contAscription? (env : Env) (h : Hooks) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  let .cast v (.valtype t) := i.desc | return none
  let resolve : ElabM (Option IValType) := match t with
    | .ref _ | .alias _ => do return some (← resolveValType i.info t)
    | _ => pure none
  -- An unknown alias is not this lane's to report.
  let some it ← tryCatch resolve (fun _ => pure none) | return none
  let .ref r := it.typ | return none
  unless contHeap env r.typ do return none
  let v' ← h.elabInstr v
  let c ← one v'
  let ok ← match ← getT c with
    | .valtype t' => valSub env i.info t' it
    | .null => do
      if r.nullable then setT c (.valtype it)
      pure r.nullable
    | .unknown | .unknownRef => do setT c (.valtype it); pure true
    | .error => pure true
    | _ => pure false
  unless ok do
    fail i.info "A cast to a continuation type is a compile-time ascription: the operand's type must already be a subtype of the target, as there is no runtime continuation cast."
  return some (.mk (.sequence [v']) ⟨#[← fresh (.valtype it)], i.info⟩ i.hints)

/-- The lane's environment for one dispatch: the module's tags and continuation types,
with reference subtyping from the hooks. -/
def laneEnv (h : Hooks) (sharedRefSub : Option (RefType → RefType → Bool) := none)
    (customDescriptors : Bool := false) : ElabM Env := do
  return { Env.ofModule (← read) customDescriptors sharedRefSub with
    refsSub := some fun loc a b => do h.refs.sub loc (← fresh (.valtype a)) b }

/-- The handlers lane, reading tags and continuation types from `ModuleEnv`. The wiring
passes the gc lane's `TypeTable.refSub` as `sharedRefSub`, and the `custom-descriptors`
flag. -/
def laneWith (sharedRefSub : Option (RefType → RefType → Bool) := none)
    (customDescriptors : Bool := false) : ElabLane where
  name := "handlers"
  run h i := do
    let env ← laneEnv h sharedRefSub customDescriptors
    if let some r ← contAscription? env h i then return some r
    match elab? env h i with
    | some k => some <$> k
    | none => pure none

def lane : ElabLane := laneWith

/-- The lane's check mode (`check_instruction` with `annotate_omitted_block`): a
`try_table`, legacy `try` or structured `try` without parameters, in a position that
expects a value of type `e`. With omitted results it takes `e` as its declared result
(upstream does the same, which is how a `try` whose every branch diverges still gets its
result type, `try_table (result i32)` around `return`); with declared results they stand,
and its value is then checked against `e`, as when no check mode applies
(`elabCheckedDescWith`). A trailing nested block of its body or of a handler or arm
synthesizes (`settleTrailing`). Other instructions are declined.

It elaborates the `try` as the lane does (`tryTableDeclared`, `tryLegacyDeclared`,
`tryCatchDeclared`, which the lane calls with `settle := false`). No earlier lane and no
cast ascription (`contAscription?`) claims a `try`, so dispatching it would reach the same
code. Its environment is the lane's (`laneEnv`); the flag it leaves at its default,
`customDescriptors`, is read only by `contResult` (`cont.new`, `cont.bind`), which the
`try` code does not reach: its statements go through `h.elabInstr`, to the lane itself. -/
def checked (h : Hooks) (e : IValType) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  let declared (typ : FuncType) : FuncType :=
    if typ.results.isEmpty then ⟨[], [e.toValType]⟩ else typ
  match i.desc with
  | .tryTable l typ cs b =>
    if !typ.params.isEmpty then return none
    let typ' := declared typ
    let r ← tryTableDeclared (← laneEnv h) h (.mk (.tryTable l typ' cs b) i.info i.hints) l typ'
      cs b #[] true
    checkWith h i.info (← one r) e
    return some r
  | .try_ l typ b cs ca =>
    if !typ.params.isEmpty then return none
    let typ' := declared typ
    let r ← tryLegacyDeclared (← laneEnv h) h (.mk (.try_ l typ' b cs ca) i.info i.hints) l
      typ' b cs ca #[] true
    checkWith h i.info (← one r) e
    return some r
  | .tryCatch l typ b arms =>
    if !typ.params.isEmpty then return none
    let typ' := declared typ
    let env ← laneEnv h
    let entries ← arms.mapM (armEntry env)
    let r ← tryCatchDeclared env h (.mk (.tryCatch l typ' b arms) i.info i.hints) l typ' b arms
      entries true
    checkWith h i.info (← one r) e
    return some r
  | _ => return none

end Silmaril.Wasm.Wax.Full.Elab.Handlers
