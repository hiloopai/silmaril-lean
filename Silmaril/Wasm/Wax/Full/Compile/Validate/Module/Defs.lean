module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Body.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Layout.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs

@[expose] public section

/-! # Wax full target validation: modules

Validation of a whole `Target.Module` (the payload of the shared target shape), whatever
mix of Core and extension constructs it uses.

* `moduleCtx` builds the validation context from the shared index layout
  (`Target.Layout`). Its subtyping is the reflexive closure of `TypeEnv.valSub`.
  Matching is reflexive in the specification, and `valSub` alone is reflexive only on
  types whose indices are in range. Every type the checker compares is in range once the
  module's types, locals and immediates pass their checks. The closure makes reflexivity
  hold outright, and with it the laws of `Decl` (`SubLaws.Thms`). The context provides:
  - type environment, with canonical rec-group equivalence and the subtyping of
    `Validate.Subtype`;
  - functions, tables, memories, globals and tags, imports first;
  - element types and the data count;
  - the declared function references.
* `checkModule` checks:
  - **types**: references stay within the group or earlier, supertypes come earlier and
    match (`func`/`struct`/`array` as in 3.0, `cont`, descriptors), descriptor clauses,
    and `cont` definitions;
  - **declarations and segments**: imports, functions, tables (with initializers),
    memories, tags, globals (constant initializers over earlier globals), element and data
    segments, exports (distinct names, indices in range) and the start function;
  - **bodies**: every body with `Validate.Body`.

The verdict has three exact classes (`Thms`):
* `outOfScope`: some body, initializer or offset uses an instruction the body checker does
  not cover. This is decided by a syntactic pre-pass (`moduleUncovered`), before any
  typing.
* `invalid msg`: everything is covered and some rule fails.
* `ok`.

Not checked here (gap table in `docs/projects/wasm/wasm-wax-full-validate.md`): the
`metadata.code.*` hint sections (`Target.Metadata`, which validation does not depend on)
and the static limits on module size.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The verdict on a module. -/
inductive ModVerdict where
  | ok
  | invalid (msg : String)
  | outOfScope (msg : String)
  deriving Repr, DecidableEq, Inhabited

/-! ## Type references and core supertype matching -/

/-- The type indices a subtype mentions. -/
def heapIdx : HeapType Nat → List Nat
  | .type x | .exact x => [x]
  | _ => []

def valIdx : BValType → List Nat
  | .ref r => heapIdx r.typ
  | _ => []

def storageIdx : BStorageType → List Nat
  | .value t => valIdx t
  | .packed _ => []

def subIdx (s : BSubType) : List Nat :=
  (match s.typ with
   | .func f => f.params.toList.flatMap (valIdx ·.2) ++ f.results.toList.flatMap valIdx
   | .struct fs => fs.toList.flatMap (storageIdx ·.2.typ)
   | .array f => storageIdx f.typ
   | .cont y => [y]) ++
  s.supertype.toList ++ s.descriptor.toList ++ s.describes.toList

/-- Field matching: a mutable field is invariant, an immutable one covariant. -/
def fieldSub (E : TypeEnv) (f g : BFieldType) : Bool :=
  f.mutable == g.mutable &&
  match f.typ, g.typ with
  | .packed p, .packed q => p == q
  | .value t, .value u => E.valSub t u && (!f.mutable || E.valSub u t)
  | _, _ => false

/-- The 3.0 part of supertype matching: the composite types match. `cont` and descriptor
clauses are `SuperExtOk`. -/
def coreSuperOk (E : TypeEnv) (s t : BSubType) : Bool :=
  match s.typ, t.typ with
  | .func f, .func g =>
    let (p₁, r₁) := sigOf f; let (p₂, r₂) := sigOf g
    p₁.length == p₂.length && r₁.length == r₂.length &&
      (p₂.zip p₁).all (fun (a, b) => E.valSub a b) && (r₁.zip r₂).all (fun (a, b) => E.valSub a b)
  | .struct fs, .struct gs =>
    gs.size ≤ fs.size && (List.range gs.size).all fun i => fieldSub E fs[i]!.2 gs[i]!.2
  | .array f, .array g => fieldSub E f g
  | .cont _, .cont _ => true
  | _, _ => false

/-- Check one type definition: `x` is its index, `stop` the end of its recursion group. -/
def checkTypeDef (E : TypeEnv) (stop x : Nat) (s : BSubType) : Except String Unit := do
  unless (subIdx s).all (· < stop) do
    throw s!"type {x} refers to a type after its recursion group"
  if let some y := s.supertype then
    unless y < x do throw s!"the supertype of type {x} is not declared before it"
    match E.types[y]? with
    | some t => unless coreSuperOk E s t do throw s!"type {x} does not match its supertype"
    | none => throw s!"unknown supertype of type {x}"
  unless checkContDef E.types s do throw s!"continuation type {x} does not wrap a function type"
  unless checkSuperExt E.types E.defSub s do
    throw s!"type {x}: supertype rule of continuations or descriptors violated"

/-- Check the members of one recursion group, from index `x`. -/
def checkMembers (E : TypeEnv) (stop : Nat) : Nat → List BSubType → Except String Unit
  | _, [] => .ok ()
  | x, s :: ss => do checkTypeDef E stop x s; checkMembers E stop (x + 1) ss

/-- Check the recursion groups from index `base`. -/
def checkGroups (E : TypeEnv) : Nat → List BRecType → Except String Unit
  | _, [] => .ok ()
  | base, g :: gs => do
    checkMembers E (base + g.size) base (g.toList.map (·.2))
    unless checkRecGroupDescriptors base (g.map (·.2)) do
      throw s!"invalid descriptor clauses in the recursion group at {base}"
    checkGroups E (base + g.size) gs

/-- Check the type definitions, group by group. -/
def checkTypeDefs (gs : List BRecType) : Except String Unit :=
  checkGroups (TypeEnv.ofGroups gs) 0 gs

/-- Check the type section: the definitions, then the well-formedness of the type
environment (`TypeEnv.Wf`, decided by `checkWf`). The second check makes every theorem
that assumes `Wf` hold for every accepted module. It is meant never to fail once the
definitions pass, and `checkWf` holds on every fixture, but that is not proved yet. -/
def checkTypes (gs : List BRecType) : Except String Unit := do
  checkTypeDefs (gs.map eraseRec)
  unless (TypeEnv.ofGroups gs).checkWf do
    throw "the type section's canonical classes are not coherent"

/-- Erase every binder name of a module's types (`eraseRec`). -/
def eraseTypes (m : Module) : Module := { m with types := m.types.map eraseRec }

/-! ## Context -/

/-- Function indices named by `ref.func` outside function bodies (`C.refs`), and by
function exports. -/
def declaredRefs (m : Module) : List Nat :=
  let exprs : List BInstr :=
    m.globals.flatMap (·.init) ++ m.tables.flatMap (·.init.getD []) ++
    m.elem.flatMap (fun e => e.init.flatten ++ e.mode.exprs) ++
    m.data.flatMap (·.mode.exprs)
  ((preorderList exprs).filterMap fun | .refFunc f => some f | _ => none) ++
    m.exports.filterMap fun e => if e.kind == .func then some e.index else none

/-- The validation context of a module. `cd`: custom descriptors are enabled (exact
allocations and exact function references). -/
def moduleCtx (m : Module) (cd : Bool) : Ctx :=
  let E := TypeEnv.ofGroups m.types
  let importExact : List Bool := m.flatImports.filterMap fun i =>
    match i.desc with | .func e _ => some e | _ => none
  { types := E.types, canon := E.canon, sub := E.closure,
    exactAlloc := cd,
    memories := m.memoryTypes.toArray, tags := m.tagTypes.toArray,
    funcs := m.funcTypes.toArray,
    funcExact := (importExact.map (cd && ·) ++ m.functions.map fun _ => cd).toArray,
    tables := m.tableTypes.toArray, globals := m.globalTypes.toArray,
    elems := (m.elem.map (·.type)).toArray, datas := m.data.length,
    refs := declaredRefs m }

/-! ## Constant expressions -/

/-- Constant instructions (3.0 extended constants, GC allocation, conversions). -/
def constInstr : BInstr → Bool
  | .const _ | .refNull _ | .refFunc _ | .globalGet _ | .refI31 | .structNew _
  | .structNewDefault _ | .structNewDesc _ | .structNewDefaultDesc _ | .arrayNew _
  | .arrayNewDefault _ | .arrayNewFixed .. | .externConvertAny | .anyConvertExtern
  | .vecConst _ => true
  | .binOp (.i32 .add) | .binOp (.i32 .sub) | .binOp (.i32 .mul)
  | .binOp (.i64 .add) | .binOp (.i64 .sub) | .binOp (.i64 .mul) => true
  | _ => false

/-- A constant expression of result type `rs`, over the globals `C.globals`. -/
def checkConst (C : Ctx) (rs : List BValType) (e : List BInstr) : Except String Unit := do
  unless e.all constInstr do throw "not a constant expression"
  for i in e do
    if let .globalGet x := i then
      match C.globals[x]? with
      | some g => if g.mutable then throw "a constant expression reads a mutable global"
      | none => throw "unknown global"
  match checkExpr C rs e with
  | .ok () => pure ()
  | .error (.invalid msg) => throw msg
  | .error (.outOfScope msg) => throw msg

/-! ## Modules -/

/-- Every expression of the module: bodies, initializers and offsets. -/
def moduleExprs (m : Module) : List (List BInstr) :=
  m.code.map (·.body) ++ m.globals.map (·.init) ++ m.tables.filterMap (·.init) ++
  m.elem.flatMap (fun e => e.init ++ [e.mode.exprs]) ++ m.data.map (·.mode.exprs)

/-- The first expression that uses an instruction the checker does not cover. -/
def moduleUncovered (m : Module) : Option (List BInstr) :=
  (moduleExprs m).find? fun e => (uncovered? e).isSome

def checkImport (C : Ctx) : ImportDesc → Except String Unit
  | .func _ t => if (C.funcType? t).isSome then pure () else throw "import of a non-function type"
  | .table t => do
    unless (checkTableLimits t.limits).toBool do throw "invalid table limits"
    unless C.heapOk t.reftype.typ do throw "invalid table type"
  | .memory l => unless (checkMemLimits l).toBool do throw "invalid memory limits"
  | .global g => unless C.valOk g.typ do throw "invalid global type"
  | .tag t => if (C.funcType? t).isSome then pure () else throw "tag of a non-function type"

/-- Check one function body in the module context `C`. -/
def checkCode (m : Module) (C : Ctx) (c : Code) (k : Nat) : Except String Unit := do
  let some (ps, rs) := C.funcType? m.functions[k]! | throw "unknown function type"
  unless c.locals.all C.valOk do throw "invalid local type"
  match checkBody { C with locals := (ps ++ c.locals).toArray, returns := rs } ps.length c.body with
  | .ok () => pure ()
  | .error (.invalid msg) => throw s!"function {m.importCount .func + k}: {msg}"
  | .error (.outOfScope msg) => throw msg

/-- Check every function body. -/
def checkCodes (m : Module) (C : Ctx) : List (Code × Nat) → Except String Unit
  | [] => .ok ()
  | (c, k) :: rest => do checkCode m C c k; checkCodes m C rest

/-- Imports, declarations, segments, exports and the start function. -/
def checkDecls (m : Module) (C : Ctx) : Except String Unit := do
  for i in m.flatImports do checkImport C i.desc
  for t in m.functions do
    unless (C.funcType? t).isSome do throw "a function's type is not a function type"
  unless m.code.length == m.functions.length do throw "function and code counts differ"
  for t in m.tables do
    unless (checkTableLimits t.type.limits).toBool do throw "invalid table limits"
    unless C.heapOk t.type.reftype.typ do throw "invalid table type"
    match t.init with
    | some e => checkConst C [.ref t.type.reftype] e
    | none => unless t.type.reftype.nullable do throw "a non-nullable table needs an initializer"
  for l in m.memories do
    unless (checkMemLimits l).toBool do throw "invalid memory limits"
  for t in m.tags do
    unless (C.funcType? t).isSome do throw "tag of a non-function type"
  let nGlobalImports := m.importCount .global
  for (g, k) in m.globals.zipIdx do
    unless C.valOk g.type.typ do throw "invalid global type"
    checkConst { C with globals := C.globals.extract 0 (nGlobalImports + k) } [g.type.typ] g.init
  for e in m.elem do
    unless C.heapOk e.type.typ do throw "invalid element type"
    for x in e.init do checkConst C [.ref e.type] x
    match e.mode with
    | .active t off =>
      match C.tables[t]? with
      | some tt =>
        unless C.sub (.ref e.type) (.ref tt.reftype) do throw "element type does not match table"
        checkConst C [addrVal tt.limits.addressType] off
      | none => throw "unknown table"
    | _ => pure ()
  for d in m.data do
    match d.mode with
    | .active mem off =>
      match C.memAt mem with
      | some a => checkConst C [addrVal a] off
      | none => throw "unknown memory"
    | .passive => pure ()
    | .declare => throw "a data segment cannot be declarative"
  for e in m.exports do
    unless e.index < m.spaceSize e.kind do throw s!"export {e.name} is out of range"
  unless (m.exports.map (·.name)).Nodup do throw "duplicate export name"
  if let some f := m.start then
    unless C.funcSig? f == some ([], []) do throw "the start function must have type [] → []"

/-- The checks after the scope pre-pass. -/
def checkCovered (m : Module) (cd : Bool) : Except String Unit := do
  checkTypes m.types
  checkDecls m (moduleCtx m cd)
  checkCodes m (moduleCtx m cd) m.code.zipIdx

/-- Validate a module. `cd` enables custom descriptors (upstream `-X custom-descriptors`);
without it a module that uses that proposal is invalid. -/
def checkModule (m : Module) (cd : Bool := true) : ModVerdict :=
  match moduleUncovered m with
  | some _ => .outOfScope "an expression uses an instruction the checker does not cover"
  | none =>
    if !cd && m.proposals.contains .customDescriptors then
      .invalid "uses custom descriptors, which are not enabled"
    else match checkCovered m cd with
      | .ok () => .ok
      | .error msg => .invalid msg

end Silmaril.Wasm.Wax.Full.Validate
