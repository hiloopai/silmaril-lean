module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.HashOrder.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Segments.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Defs

@[expose] public section

/-! # Module integration: Wax module → text module (vertical slice)

The module-level driver: `Typing.f` followed by `To_wasm.module_`, from
`src/lib-wax/typing.ml` and `src/lib-conversion/to_wasm.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). It takes a parsed full-Wax module
(`Full.Syntax`) and produces the text-instance module (`Target.TextModule`). The text
resolver (T3) then turns that into a binary `Output`, and the WAT printer (T4) prints it.

The fields handled:
* type definitions and value-type aliases;
* functions (body elaborated with the registered lanes, then lowered);
* globals, with an annotated or an inferred type;
* single imports of functions, globals, memories, tables and tags;
* import blocks, flattened unless compact imports are enabled, in which case a block
  of two or more becomes one per-item group;
* memories, with their data segments, and tags;
* tables, with an optional initializer;
* data and element segments, passive or active;
* module annotations (`#![module = …]`, `#![feature = …]`).

Each field also brings its sibling fields: inline exports, guarded exports and
`#[start]`. Field order follows upstream: features first, imports moved to the front
when a definition precedes one (`reorder_imports`, without conditionals).

Conditional fields (`#[if]`) are not handled yet. They are reported, never dropped.

The environment is built in source order:
* functions and imports are visible everywhere;
* a global is visible to the globals after it and to every function body;
* a table initializer sees only the imported globals;
* segment offsets and element initializers see the globals declared before them, as
  upstream (a later global is unbound); they are typed in source order.

Segment offsets, element initializers and table initializers are constant expressions,
checked against the expected type: the address type for an offset, the element type
for an initializer.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target Elab

/-- A run's selection: the side it takes at each conditional it reaches, by the
conditional field's source span (`none`: not reached). -/
abbrev Selection := Loc → Option Bool

/-- Owner-run scopes (`Conditions.Plan`, upstream's `Cond_plan`): the primary run's
selection, for the code outside every branch, and for each branch the selection of the
run that owns it. -/
structure OwnerScopes where
  primary : Selection
  owner : Loc → Bool → Option Selection
  /-- The run owning each branch (run 0 is the primary run). -/
  ownerRun : Loc → Bool → Option Nat := fun _ _ => none
  /-- Each run's selection. -/
  runSelection : Nat → Selection := fun _ _ => none
  /-- How many runs the plan has. -/
  runs : Nat := 0
  /-- A run's partial reference lowering (`Pipeline.Provenance`): a side the scopes give
  no owner is a hole (left empty, not lowered), not an error. -/
  partialRef : Bool := false
  /-- The run owning the top level (0, the primary run, for a combined lowering). -/
  topRun : Nat := 0

/-- Module options: `-X compact-import-section`, and the `-X` features the lanes read
(`custom-descriptors`). -/
structure ModuleOptions where
  compactImports : Bool := false
  features : List (Full.Feature × Bool) := []
  /-- When set, each branch is typed in its owner run's environment and the code outside
  branches in the primary run's, instead of the union with `branchScope`. -/
  owners : Option OwnerScopes := none

/-- The function type a declaration refers to: its signature, or its named type. -/
def funcSigOf (types : List (String × SubType)) (typ : Option Ident) (sign : Option FuncType) :
    Except String FuncType :=
  match sign, typ with
  | some s, _ => .ok s
  | none, some t => match types.lookup t.desc with
    | some { typ := .func f, .. } => .ok f
    | _ => .error s!"`{t.desc}` is not a function type"
  | none, none => .ok ⟨[], []⟩

def sigOf (f : FuncType) : FuncSig := ⟨f.params.map (·.desc.2), f.results⟩

def addrType : AddrType → Target.AddressType | .i32 => .i32 | .i64 => .i64

def limitsOf (a : AddrType) (l : Option Full.Limits) (page : Option Nat) (shared : Bool) : Target.Limits :=
  let (mi, ma) := l.getD (0, none)
  { min := mi.toNat, max := ma.map (·.toNat), addressType := addrType a, pageSizeLog2 := page, shared }

/-- `import_name`: `#[import = "n"]`, else the declared name. -/
def importName (d : ImportDecl) : Except String String :=
  match d.attributes.find? fun a => a.name == "import" && (stringValue? a.value).isSome with
  | some a => (stringValue? a.value).getD (.ok d.id.desc)
  | none => .ok d.id.desc

/-- `import_desc_and_kind`. -/
def importDesc (remap : String → String) (d : ImportDecl) : Text.ImportDesc × ExternKind :=
  match d.kind with
  | .func typ sign exact =>
    (.func exact (typ.map (index remap), sign.map (funcType remap)), .func)
  | .global m t => (.global (globalType remap m t), .global)
  | .tag typ sign => (.tag (typ.map (index remap), sign.map (funcType remap)), .tag)
  | .memory a l p sh => (.memory (limitsOf a l p sh), .memory)
  | .table a rt l => (.table ⟨limitsOf a l none false, refType remap rt⟩, .table)

/-- The synthesized `<string>` type: `(array (mut i8))`, final. -/
def stringType : SubType := ⟨.array ⟨true, .packed .i8⟩, none, true, none, none⟩

/-- The module-wide environment of a module, in source order. Global types that need
inference are filled in by `lowerModule` as it goes. -/
def collectEnv (fields : List (Located (ModuleField Loc))) : Except String (List (String × SubType) × ModuleEnv) := do
  let mut types : List (String × SubType) := []
  let mut env : ModuleEnv := {}
  for f in fields do
    match f.desc with
    | .type_ r => types := types ++ r.map fun m => (m.desc.1.desc, m.desc.2)
    | .typeAlias n t => env := { env with aliases := env.aliases ++ [(n.desc, t)] }
    | _ => pure ()
  for f in fields do
    let imported : List ImportDecl := match f.desc with
      | .import_ _ d => [d.desc]
      | .importGroup _ ds => ds.map (·.desc)
      | _ => []
    for d in imported do
      if let .func typ sign _ := d.kind then
        let s ← funcSigOf types typ sign
        env := { env with functions := env.functions ++ [(d.id.desc, sigOf s)] }
        -- An imported function with an inline signature also declares `<func:f>`.
        if typ.isNone then
          types := types ++ [(s!"<func:{d.id.desc}>", ⟨.func s, none, true, none, none⟩)]
      if let .global m t := d.kind then
        env := { env with globals := env.globals ++ [(d.id.desc, m, t)] }
      if let .tag typ sign := d.kind then
        env := { env with tags := env.tags ++ [(d.id.desc, ← funcSigOf types typ sign)] }
      if let .memory a _ p sh := d.kind then
        env := { env with memories := env.memories ++ [(d.id.desc, a, p, sh)] }
      if let .table a rt _ := d.kind then
        env := { env with tables := env.tables ++ [(d.id.desc, a, rt)] }
    match f.desc with
    | .func n typ sign _ _ =>
      let s ← funcSigOf types typ sign
      env := { env with functions := env.functions ++ [(n.desc, sigOf s)] }
      -- `fundecl_typ`: an inline signature declares the type `<func:f>` (`add_type`).
      if typ.isNone then
        let st : SubType := ⟨.func s, none, true, none, none⟩
        types := types ++ [(s!"<func:{n.desc}>", st)]
    | .tag n typ sign _ =>
      env := { env with tags := env.tags ++ [(n.desc, ← funcSigOf types typ sign)] }
    | .memory n a _ p sh data _ =>
      env := { env with memories := env.memories ++ [(n.desc, a, p, sh)],
                        datas := env.datas ++ data.filterMap (·.name.map (·.desc)) }
    | .table n a rt _ _ _ => env := { env with tables := env.tables ++ [(n.desc, a, rt)] }
    | .elem n rt _ _ _ => env := { env with elems := env.elems ++ [(n.desc, rt)] }
    | .data (some n) _ _ _ => env := { env with datas := env.datas ++ [n.desc] }
    | _ => pure ()
  -- `<string>`: the type of an untyped string literal, a final `(array (mut i8))` alone
  -- in its group, synthesized only when no declared type is one (the gc lane builds
  -- strings with the last such type).
  let groups := fields.filterMap fun f => match f.desc with | .type_ r => some r | _ => none
  let declared := Elab.GC.TypeTable.ofRecTypes groups
  unless declared.any (Elab.GC.isDefaultString declared ·.name) do
    types := types ++ [("<string>", stringType)]
  -- The recursion groups: the declared ones, and a singleton for every other type.
  let declaredGroups := groups.map (·.map (·.desc.1.desc))
  let mut recGroups : List (List String) := []
  for (n, _) in types do
    unless recGroups.any (·.contains n) do
      recGroups := recGroups ++ [(declaredGroups.find? (·.contains n)).getD [n]]
  return (types, { env with types, recGroups })

def liftDiag {α : Type} (e : Except Diag α) : Except String α :=
  e.mapError fun d => s!"{d.loc.start}-{d.loc.stop}: {d.message}"

/-- Whether a text field is an import (`reorder_is_import`) or a definition
(`reorder_defines`). -/
def isImportField : Text.ModuleField → Bool
  | .import_ .. | .importGroup1 .. | .importGroup2 .. => true
  | _ => false
def isDefiningField : Text.ModuleField → Bool
  | .func .. | .memory .. | .table .. | .tag .. | .global .. | .stringGlobal .. => true
  | _ => false

/-- A text field's conditional guard: the enclosing `(@if …)` nodes, each with its
identity (the reference compiler compares node locations), its condition and whether it
is the then-branch. -/
abbrev Guard := List (Nat × Text.Cond × Bool)

/-- Flatten `(@if …)` fields into guarded leaves, numbering the nodes from `next`. -/
partial def flattenGuarded (fs : List Text.ModuleField) (guard : Guard) (next : Nat) :
    List (Guard × Text.ModuleField) × Nat :=
  fs.foldl (fun (acc, n) f => match f with
    | .moduleIf c th el =>
      let (t, n') := flattenGuarded th (guard ++ [(n, c, true)]) (n + 1)
      let (e, n'') := match el with
        | some e => flattenGuarded e (guard ++ [(n, c, false)]) n'
        | none => ([], n')
      (acc ++ t ++ e, n'')
    | f => (acc ++ [(guard, f)], n)) ([], next)

/-- `mutually_exclusive`: two guards enter a shared node on opposite branches. -/
def mutuallyExclusive : Guard → Guard → Bool
  | (i, _, b) :: r, (j, _, b') :: r' => i == j && (b != b' || mutuallyExclusive r r')
  | _, _ => false

/-- Guards as the reference compares them: node by node. -/
def sameGuard (g g' : Guard) : Bool :=
  g.length == g'.length && (g.zip g').all fun ((i, _, b), (j, _, b')) => i == j && b == b'

/-- Whether `reorderGuarded` moves any field: some import follows a definition it does
not exclude. Exactly when it is false, `reorderGuarded` returns its input unchanged. -/
def reorderGuardedNeeded (fs : List Text.ModuleField) : Bool :=
  let flat := (flattenGuarded fs [] 0).1
  (flat.foldl (fun (defs, need) (g, f) =>
    if isImportField f then (defs, need || defs.any (!mutuallyExclusive · g))
    else (if isDefiningField f then g :: defs else defs, need)) ([], false)).2

/-- `reorder_imports` (`src/lib-conversion/to_wasm.ml`): when an import follows a
definition it does not exclude, the fields are flattened into guarded leaves, imports
moved before the rest (stably), and runs of leaves with the same guard wrapped back in
their `(@if …)` nodes. Otherwise the fields are unchanged. -/
def reorderGuarded (fs : List Text.ModuleField) : List Text.ModuleField :=
  let flat := (flattenGuarded fs [] 0).1
  if !reorderGuardedNeeded fs then fs else
  let parts := flat.filter (isImportField ·.2) ++ flat.filter (!isImportField ·.2)
  let rec wrap : Guard → List Text.ModuleField → List Text.ModuleField
    | [], fields => fields
    | (_, c, true) :: rest, fields => [.moduleIf c (wrap rest fields) none]
    | (_, c, false) :: rest, fields => [.moduleIf c [] (some (wrap rest fields))]
  let rec rebuild (l : List (Guard × Text.ModuleField)) (fuel : Nat) : List Text.ModuleField :=
    match fuel, l with
    | 0, _ | _, [] => []
    | fuel + 1, (g, _) :: _ =>
      let same := l.takeWhile (sameGuard g ·.1)
      wrap g (same.map (·.2)) ++ rebuild (l.drop same.length) fuel
  rebuild parts parts.length

/-- `reorder_imports` for a module without conditionals: imports move to the front,
stably, only when some definition precedes an import. -/
def needsReorder (fs : List Text.ModuleField) : Bool :=
  (fs.foldl (fun (seenDef, need) f =>
    (seenDef || isDefiningField f, need || (seenDef && isImportField f))) (false, false)).2

def reorderImports (fs : List Text.ModuleField) : List Text.ModuleField :=
  if needsReorder fs then fs.filter isImportField ++ fs.filter (!isImportField ·) else fs

/-- `register_function`: each function's reference type name (declared, or the
synthesized `<func:f>` of an inline signature) and whether references to it are exact. -/
def funcRefsOf (fields : List (Located (ModuleField Loc))) (customDescriptors : Bool := false) :
    List (String × String × Bool) :=
  fields.flatMap fun f => match f.desc with
    -- A module-defined function has exactly its declared type, so a reference to it is
    -- exact; exact references belong to custom descriptors, so only with them enabled.
    | .func n typ _ _ _ => [(n.desc, (typ.map (·.desc)).getD s!"<func:{n.desc}>", customDescriptors)]
    | .import_ _ d => imp d.desc
    | .importGroup _ ds => ds.flatMap (imp ·.desc)
    | _ => []
where
  imp (d : ImportDecl) : List (String × String × Bool) := match d.kind with
    | .func typ _ exact => [(d.id.desc, (typ.map (·.desc)).getD s!"<func:{d.id.desc}>", exact)]
    | _ => []

/-! ## Synthesized types and the declarative segment

The typer names some types it creates: `<func:f>` for the type of a function declared
with an inline signature and used as a value, and `<string>` for the default string
array. The lowering refers to them by name. `To_wasm.module_` then emits each one that
is referenced as an extra type definition after the module's fields (`extra_types`),
followed by a declarative element segment listing the functions used as values inside
function bodies (`elem_declare`). The reference compiler does not reuse a declared type
for `<func:f>`, even an identical one: `type ft = fn(x: i32) -> i32` does not replace
`<func:id>`. -/

def heapRef : Target.HeapType TIdx → List String
  | .type (.id n) | .exact (.id n) => [n]
  | _ => []

def valRef : TValType → List String
  | .ref r => heapRef r.typ
  | _ => []

/-- The type names an instruction refers to (not its nested instructions). -/
def typeRefs : TInstr → List String
  | .callRef (.id t) | .returnCallRef (.id t) => [t]
  | .callIndirect _ (some (.id t), _) | .returnCallIndirect _ (some (.id t), _) => [t]
  | .refNull h => heapRef h
  | .refTest r | .refCast r | .refCastDescEq r => heapRef r.typ
  | .brOnCast _ a b | .brOnCastFail _ a b | .brOnCastDescEq _ a b | .brOnCastDescEqFail _ a b =>
    heapRef a.typ ++ heapRef b.typ
  | .structNew (.id t) | .structNewDefault (.id t) | .structNewDesc (.id t)
  | .structNewDefaultDesc (.id t) | .structGet _ (.id t) _ | .structSet (.id t) _
  | .arrayNew (.id t) | .arrayNewDefault (.id t) | .arrayNewFixed (.id t) _
  | .arrayNewData (.id t) _ | .arrayNewElem (.id t) _ | .arrayGet _ (.id t) | .arraySet (.id t)
  | .arrayFill (.id t) | .arrayInitData (.id t) _ | .arrayInitElem (.id t) _
  | .contNew (.id t) | .refGetDesc (.id t) => [t]
  | .arrayCopy (.id a) (.id b) | .contBind (.id a) (.id b) => [a, b]
  | .select (some ts) => ts.flatMap valRef
  | .block _ (some (.typeUse (some (.id t), _))) _ | .loop _ (some (.typeUse (some (.id t), _))) _
  | .if _ (some (.typeUse (some (.id t), _))) _ _ => [t]
  | _ => []

/-- The instructions of a text field's bodies and initializers. -/
partial def fieldInstrs : Text.ModuleField → List TInstr
  | .func _ _ _ body _ _ => preorderList body
  | .moduleIf _ th el => th.flatMap fieldInstrs ++ ((el.map (·.flatMap fieldInstrs)).getD [])
  | .global _ _ init _ => preorderList init
  | .table _ _ (.expr e) _ => preorderList e
  | .elem _ _ init mode =>
    init.flatMap preorderList ++ match mode with | .active _ off => preorderList off | _ => []
  | .data _ _ (.active _ off) => preorderList off
  | _ => []

/-- `ref.func` targets in a list of instructions. -/
def refFuncs (is : List TInstr) : List String :=
  is.filterMap fun | .refFunc (.id f) => some f | _ => none

/-- `extra_types` and `elem_declare` for the lowered fields. `sigs` gives each function
declared with an inline signature. -/
def synthesizedFields (remap : String → String) (sigs : List (String × FuncType))
    (fields : List Text.ModuleField) (declare : Bool := true) : List Text.ModuleField :=
  let insns := fields.flatMap fieldInstrs
  -- Both lists come out in the reference's hash-table traversal order (`HashOrder`).
  let referenced := HashOrder.foldOrder ((insns.flatMap typeRefs).filter
    fun n => n.startsWith "<func:" || n == "<string>")
  let extra := referenced.filterMap fun n =>
    if n == "<string>" then
      some (.types #[(some n, { typ := .array (fieldType remap ⟨true, .packed .i8⟩), supertype := none, final := true })])
    else
    let f := ((n.drop 6).dropEnd 1).toString
    (sigs.lookup f).map fun sg =>
      Text.ModuleField.types #[(some n, { typ := .func (funcType remap sg), supertype := none, final := true })]
  -- `elem_declare`: functions used as values inside functions and not outside.
  let inFuncs := (fields.flatMap fun | .func _ _ _ b _ _ => refFuncs (preorderList b) | _ => []).eraseDups
  let outside := fields.flatMap fun | .func .. => [] | f => refFuncs (fieldInstrs f)
  let declared := (HashOrder.foldOrder inFuncs).filter (!outside.contains ·)
  let elem : List Text.ModuleField :=
    if declared.isEmpty || !declare then [] else
      [.elem none ⟨false, .func⟩ (declared.map fun f => [.refFunc (.id f)]) .declare]
  extra ++ elem

/-- `expand_splices`: replace the leading `..` of a struct with its supertype's fields.
Groups are expanded in source order, and members within a group too, so a parent is
already expanded when a child inherits from it. A supertype later in the same group (or
the type itself) contributes nothing: it is reported as unbound by the type-section
check. -/
def expandSplices (m : Module Loc) : Except String (Module Loc) := do
  let mut done : List (String × SubType) := []
  let mut out : Module Loc := []
  for f in m do
    match f.desc with
    | .type_ r =>
      let mut group : List (String × SubType) := []
      let mut r' : RecType := []
      for x in r do
        let (n, st) := x.desc
        let mut st := st
        if let .struct (s :: delta) := st.typ then
          if isSpliceField s then
            let parent ← match st.supertype with
              | none => throw s!"{s.loc.start}-{s.loc.stop}: `..` requires a supertype to inherit fields from (write `type t: super = \{ .., ... }`)."
              | some sup =>
                -- An earlier member of this group, else an earlier group.
                match group.lookup sup.desc <|> (if r.any (·.desc.1.desc == sup.desc) then none
                    else done.lookup sup.desc) with
                | some { typ := .struct pf, .. } => pure pf
                | some _ => throw s!"{sup.loc.start}-{sup.loc.stop}: `..` can only inherit fields from a struct supertype; '{sup.desc}' is not a struct."
                | none => pure []
            st := { st with typ := .struct (parent ++ delta) }
        group := group ++ [(n.desc, st)]
        r' := r' ++ [{ x with desc := (n, st) }]
      done := done ++ group
      out := out ++ [{ f with desc := .type_ r' }]
    | _ => out := out ++ [f]
  return out

/-- A constant expression of a module field (`type_data_offset`, an element or table
initializer): elaborated, checked against `expected`, checked constant against `env`'s
globals, and lowered. -/
def constExpr (env : ModuleEnv) (cfg : Config) (lanes : List LowerLane) (info : TypeInfo)
    (expected : ValType) (e : Instr Loc) : Except String (List TInstr) := do
  let (code, _) ← liftDiag <| Elab.run env do
    let i' ← elabWith cfg e
    let ity ← resolveValType e.info expected
    checkWith (mkHooks cfg) e.info (← one i') ity
    let store := (← get).store
    if let .error msg := Check.constant ⟨store, {}⟩ (env.globals.map fun (g, m, _) => (g, m)) i' then
      fail e.info msg
    match ((lowerWith lanes i').run ⟨store, info⟩).run {} with
    | .ok (code, _) => pure code
    | .error msg => fail e.info msg
  return code

def addrValType : AddrType → ValType | .i32 => .i32 | .i64 => .i64

/-- The literal text of an offset written as an integer literal (`derive_min_pages`). -/
def literalOffset (e : Instr Loc) : Option String :=
  match e.desc with | .int s => some s | _ => none

/-- `table` limits (`check_limits` with `max_table_size`). -/
def checkTableLimits (a : AddrType) (l : Option Full.Limits) : Except String Unit := do
  let max : Nat := match a with | .i32 => 2 ^ 32 - 1 | .i64 => 2 ^ 64 - 1
  if let some (mi, ma) := l then
    match ma with
    | none => if mi.toNat > max then throw s!"The table size is too large. It should be less than {max}."
    | some ma =>
      if mi.toNat > ma.toNat then throw "The table maximum size should be larger than the minimal size."
      if ma.toNat > max then throw s!"The table size is too large. It should be less than {max}."

/-- The deferred part of a field: data and element segments, typed once every global
is known. -/
def segmentFields (env : ModuleEnv) (cfg : Config) (lanes : List LowerLane) (info : TypeInfo)
    (f : Located (ModuleField Loc)) : Except String (List Text.ModuleField) := do
  let offsetIn (kind : String) (n : Ident) (a? : Option AddrType) (off : Instr Loc) := do
    match a? with
    | some a => constExpr env cfg lanes info (addrValType a) off
    | none => throw s!"{locPrefix n.loc}The {kind} '{n.desc}' is not bound."
  match f.desc with
  | .memory n a _ _ _ data _ =>
    data.mapM fun d => do
      d.init.forM checkDataElem
      let off ← constExpr env cfg lanes info (addrValType a) d.offset
      return .data (d.name.map (·.desc)) (d.init.map (dataElem id)) (.active (.id n.desc) off)
  | .data n mode init _ => do
    init.forM checkDataElem
    let mode ← match mode with
      | .passive => pure .passive
      | .active mem off => do
        let a? := (env.memories.lookup mem.desc).map (·.1)
        pure (Text.DataMode.active (.id mem.desc) (← offsetIn "memory" mem a? off))
    return [.data (n.map (·.desc)) (init.map (dataElem id)) mode]
  | .elem n rt mode init _ => do
    let mode ← match mode with
      | .passive => pure .passive
      | .active tab off => do
        let a? := (env.tables.lookup tab.desc).map (·.1)
        -- The segment's type must be a subtype of the table's (Wasm validation).
        if let some (_, trt) := env.tables.lookup tab.desc then
          let (ok, _) ← liftDiag <| Elab.run env do
            let c ← fresh (.valtype (← resolveValType f.loc (.ref rt)))
            let t ← resolveValType f.loc (.ref trt)
            return (← cfg.refs.sub f.loc c t) != some false
          unless ok do
            throw s!"{locPrefix f.loc}Type mismatch: the element segment's type is not a subtype of the table element type."
        pure (Text.ElemMode.active (.id tab.desc) (← offsetIn "table" tab a? off))
    let init ← init.mapM (constExpr env cfg lanes info (.ref rt))
    return [.elem (some n.desc) (refType id rt) init mode]
  | _ => return []

/-- An imported function declared with an inline signature. -/
def importSig (d : ImportDecl) : List (String × FuncType) := match d.kind with
  | .func none (some sg) _ => [(d.id.desc, sg)]
  | _ => []

/-- Whether a module declares `#![feature = "custom-descriptors"]` (`apply_declared_features`). -/
def declaresCustomDescriptors (m : Module Loc) : Bool :=
  m.any fun f => match f.desc with
    | .moduleAnnotation attrs => attrs.any fun a =>
        a.name == "feature" && (stringValue? a.value).any (fun r => r.toOption == some "custom-descriptors")
    | _ => false

/-- Whether custom descriptors are enabled: `-X custom-descriptors`, or declared by the
module. -/
def customDescriptorsOn (m : Module Loc) (opts : ModuleOptions) : Bool :=
  declaresCustomDescriptors m ||
    ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false

/-! ## Conditional fields

A module whose `#[if]` fields are left unresolved by `-D` lowers to a text module whose
`moduleIf` fields carry the lowered branches, as upstream's `Module_if_annotation`. Each
branch is lowered in its own scope, its declarations first (`branchScope`); the code
after a conditional sees the then-branch's declarations first, as upstream's primary
run. A name may be declared differently in two branches: the pipeline validates the
stitched output in every configuration (`Pipeline.checkStitchedCommuting`). Reported, never
approximated:
* data and element segments, memories with data, and module annotations inside a branch.
Typing each configuration is the pipeline's job (`Pipeline.compileWat`); the lowering
here assumes it. -/

/-- The fields of a module with every conditional's branches spliced in place. -/
partial def flattenConditionals (fs : List (Located (ModuleField Loc))) : List (Located (ModuleField Loc)) :=
  fs.flatMap fun f => match f.desc with
    | .conditional _ th el => flattenConditionals th.desc ++ ((el.map (flattenConditionals ·.desc)).getD [])
    | _ => [f]

/-- The fields a run's selection keeps: each conditional it reaches replaced by the
selected branch's fields, one it does not reach dropped. -/
partial def flattenSelected (sel : Selection) (fs : List (Located (ModuleField Loc))) :
    List (Located (ModuleField Loc)) :=
  fs.flatMap fun f => match f.desc with
    | .conditional _ th el => match sel f.loc with
      | some true => flattenSelected sel th.desc
      | some false => ((el.map (flattenSelected sel ·.desc)).getD [])
      | none => []
    | _ => [f]

def hasConditionalField (m : Module Loc) : Bool :=
  m.any fun f => f.desc matches .conditional ..

/-- `struct_field_names`: the declared field names of each struct type. -/
def typeInfo (types : List (String × SubType)) : TypeInfo :=
  { structFields := fun n => match types.lookup n with
      | some { typ := .struct fs, .. } => some (fs.map (·.desc.1.desc))
      | _ => none }

/-- A branch's own declarations first: its type definitions (and their recursion
groups), aliases, function signatures, tags, memories, tables and element segments
shadow those of other branches while it is lowered. This approximates upstream's owner
runs. It does not shadow imported declarations (globals are scoped by lowering order
instead), so an import in one branch can lose to another branch's definition of the
same name. `Pipeline.lowerConditional`
never treats it as exact (`Pipeline.heuristicAdmits`, `Pipeline.checkStitchedCommuting`). -/
def branchScope (types : List (String × SubType)) (fs : List (Located (ModuleField Loc)))
    (env : ModuleEnv) : Except String ModuleEnv := do
  let groups := fs.filterMap fun f => match f.desc with | .type_ r => some r | _ => none
  let ownTypes := groups.flatMap fun r => r.map fun m => (m.desc.1.desc, m.desc.2)
  let types := ownTypes ++ types
  let mut aliases := []
  let mut functions := []
  let mut tags := []
  let mut memories := []
  let mut tables := []
  let mut elems := []
  for f in fs do
    match f.desc with
    | .typeAlias n t => aliases := aliases ++ [(n.desc, t)]
    | .func n typ sign _ _ => functions := functions ++ [(n.desc, sigOf (← funcSigOf types typ sign))]
    | .tag n typ sign _ => tags := tags ++ [(n.desc, ← funcSigOf types typ sign)]
    | .memory n a _ p sh _ _ => memories := memories ++ [(n.desc, a, p, sh)]
    | .table n a rt _ _ _ => tables := tables ++ [(n.desc, a, rt)]
    | .elem n rt _ _ _ => elems := elems ++ [(n.desc, rt)]
    | _ => pure ()
  return { env with aliases := aliases ++ env.aliases, functions := functions ++ env.functions
                    tags := tags ++ env.tags, types := ownTypes ++ env.types
                    recGroups := groups.map (·.map (·.desc.1.desc)) ++ env.recGroups
                    memories := memories ++ env.memories, tables := tables ++ env.tables
                    elems := elems ++ env.elems }

/-- The rolling globals of a run with selection `sel`, from its already-collected imported
globals (`collectEnv` of its selection): those imports, then the globals defined so far
(`defined`, each with the field-level branches enclosing it) on the branches `sel`
takes. Pure: the selection is collected once, by the caller. -/
def rollingGlobals (imports : List (String × Bool × ValType)) (sel : Selection)
    (defined : List ((String × Bool × ValType) × List (Loc × Bool))) : List (String × Bool × ValType) :=
  imports ++ (defined.filter fun (_, p) => p.all fun (k, s) => sel k == some s).map (·.1)

/-- With owner scopes, the globals a run's selection holds: its imported globals, then the
globals defined so far (`defined`, each with the field-level branches enclosing it) on
the branches it takes, not another run's running list. -/
def ownerGlobalsOf (module_ : List (Located (ModuleField Loc))) (sel : Selection)
    (defined : List ((String × Bool × ValType) × List (Loc × Bool))) :
    Except String (List (String × Bool × ValType)) := do
  let (_, e) ← collectEnv (flattenSelected sel module_)
  pure (rollingGlobals e.globals sel defined)

/-- The provenance of the statement-level conditionals of a body, from the plan's own
items: each side's owner run and its nested nodes. -/
partial def stmtNodes (ownerRun : Loc → Bool → Option Nat) (is : List Conditions.Item) :
    List Pipeline.Provenance.StmtNode :=
  is.filterMap fun
    | .cond k _ th el => some (.node (ownerRun k true, stmtNodes ownerRun th)
        (el.map fun e => (ownerRun k false, stmtNodes ownerRun e)))
    | .body .. => none

/-- The fixed context of the field loop. -/
structure FieldCtx where
  types : List (String × SubType)
  env0 : ModuleEnv
  cfg : Config
  lanes : List LowerLane
  info : TypeInfo
  opts : ModuleOptions
  /-- Inside a conditional branch. -/
  inBranch : Bool := false
  /-- With owner scopes: the whole module, and the selection of the run whose
  environment is in effect. -/
  module_ : List (Located (ModuleField Loc)) := []
  selection : Selection := fun _ => none
  /-- The field-level branches enclosing the fields being lowered, outermost first. -/
  path : List (Loc × Bool) := []
  /-- With owner scopes, the run owning the current scope (0, the primary run, outside
  every branch). -/
  run : Nat := 0
  /-- The first pass (`lowerModule`): only globals are typed; function bodies are
  skipped. -/
  globalsOnly : Bool := false
  /-- After the first pass: every global of the module, with the field-level branches
  enclosing it, and the full running list. A function body sees all of them, later
  ones included (upstream's `globals` pass types every global before any body). -/
  allDefined : List ((String × Bool × ValType) × List (Loc × Bool)) := []
  allGlobals : List (String × Bool × ValType) := []
  /-- With owner scopes, the imported globals of this scope's selection, collected once
  when the scope is entered (the top level, or a side), for its functions' rolling
  globals. -/
  scopeImports : List (String × Bool × ValType) := []

/-- The state of the field loop. -/
structure FieldState where
  env : ModuleEnv
  out : List Text.ModuleField := []
  name : Option String := none
  /-- Every global defined so far, in any branch, with the branches enclosing it: with
  owner scopes, a scope sees those its run's selection takes (`ownerGlobals`). -/
  defined : List ((String × Bool × ValType) × List (Loc × Bool)) := []
  /-- With owner scopes, the provenance of `out`, one piece per field
  (`Pipeline.Provenance`). -/
  prov : List Pipeline.Provenance.Piece := []
  /-- Whether `prov` accounts for every emitted piece: false once a field is emitted as a
  conditional the plan does not own (an attribute guard's `(@if …)` export), which the
  parity check does not cover. -/
  provComplete : Bool := true

/-- The fields of `module_`, in order; a conditional lowers each branch in turn. -/
partial def lowerFields (C : FieldCtx) (fields : List (Located (ModuleField Loc))) (st0 : FieldState) :
    Except String FieldState := do
  let remap : String → String := id
  let mut st := st0
  for f in fields do
    let n0 := st.out.length
    match f.desc with
    | .type_ r =>
      let rt ← recType remap r
      st := { st with out := st.out ++ [.types rt] }
    | .typeAlias n t => st := { st with out := st.out ++ [.typeAlias n.desc (valType remap t)] }
    | .func n typ sign (label, body) attrs =>
      unless C.globalsOnly do
        let s ← funcSigOf st.env.types typ sign
        let params := s.params.map (·.desc)
        -- A function body sees every global of its scope, later ones included: with owner
        -- scopes, its run's rolling globals over all definitions; otherwise the running
        -- list, then the later globals not yet in it.
        let fenv : ModuleEnv ← match C.opts.owners with
          -- The scope's imports were collected when it was entered: no module-wide
          -- collection per function.
          | some _ => pure { st.env with globals := rollingGlobals C.scopeImports C.selection C.allDefined }
          -- Without owner scopes, the second pass adds globals in the first pass's order
          -- (function bodies add none), so the running list is a prefix of the full one
          -- and a function sees the full list. Checked by names in O(n) (a global's type
          -- is its definition's, typed once per pass in the same order); should it fail, the
          -- later globals are appended as before (O(n²) per function).
          | none =>
            if (C.allGlobals.take st.env.globals.length).map (·.1) == st.env.globals.map (·.1) then
              pure { st.env with globals := C.allGlobals }
            else
              let later := C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g))
              pure { st.env with globals := st.env.globals ++ later }
        -- Owner replay: with owner scopes, a body holding statement-level conditionals is
        -- elaborated once per run that owns one of its branches, and last by the run owning
        -- this scope, each in its own environment and along its own path; every branch is
        -- taken from its owner run's elaboration (`Elab.Config.replay`). Runs are replayed
        -- in decreasing order: a nested branch's owner is never earlier than its enclosing
        -- branch's, and this scope's run is the earliest to reach the body.
        let items := body.flatMap Conditions.instrItems
        let (typed, store) ← match C.opts.owners with
          | some os =>
            if items.isEmpty then liftDiag (Elab.run fenv (elabFuncWith C.cfg params s.results body f.loc label))
            else do
              let owners := ((Conditions.branches items).filterMap fun (k, side) => os.ownerRun k side).eraseDups
              let others := (owners.filter (· != C.run)).mergeSort (· ≥ ·)
              let mut envs : List (Nat × ModuleEnv) := []
              for r in others do
                let sel := os.runSelection r
                let (_, e) ← match collectEnv (flattenSelected sel C.module_) with
                  | .ok r => pure r
                  | .error msg => throw s!"{f.loc.start}-{f.loc.stop}: not lowered yet: the environment of owner run {r} cannot be collected: {msg} (module lane)"
                -- The run's own rolling globals: its imports (from the environment just
                -- collected, `e.globals`) and the globals defined so far on the branches it
                -- takes, not the scope's list. The selection is collected once.
                let er : ModuleEnv := { e with globals := rollingGlobals e.globals sel C.allDefined,
                                               selection := sel, run := r, replayFinal := false }
                envs := envs ++ [(r, er)]
              envs := envs ++ [(C.run, { fenv with run := C.run, replayFinal := true })]
              let cfgR := { C.cfg with replay := some os.ownerRun, replayPartial := os.partialRef }
              liftDiag (Elab.run fenv do
                -- Each run starts from the function's entry state; only the inference
                -- store and the recordings carry over.
                let entry ← get
                let mut result := []
                for (r, e) in envs do
                  let now ← get
                  set { entry with store := now.store, replayed := now.replayed, unfilled := now.unfilled }
                  -- The lowered run is checked to the end of its body, also in a partial
                  -- reference: its own path is complete, and the end types its values (a
                  -- trailing literal takes the function's result type). A run that is not
                  -- lowered is checked to the end too, when its path allows: only a
                  -- forced run on an inconsistent path (upstream's Phase B) may fail
                  -- there, and is then elaborated without the end-of-body check
                  -- (`tryCatch` on this state monad restores the state before the try).
                  let b ← withReader (fun _ => e) <|
                    if r == C.run then elabFuncWith cfgR params s.results body f.loc label
                    else tryCatch (elabFuncWith cfgR params s.results body f.loc label)
                      fun _ => elabFuncPartial cfgR params s.results body f.loc label
                  if r == C.run then result := b
                pure result)
          | none => liftDiag (Elab.run fenv (elabFuncWith C.cfg params s.results body f.loc label))
        let field ← lowerFuncWith C.lanes ⟨store, C.info⟩ n typ sign typed attrs label
        let guarded ← guardedExportFields .func n.desc attrs
        st := { st with out := st.out ++ [field] ++ startFields n.desc attrs ++ guarded }
    | .global n mutable typ init attrs =>
      -- Owner replay covers function bodies only. A statement-level conditional cannot
      -- reach a global initializer from Wax source: a bare `#[if]` there does not parse,
      -- and a block holding one is not a constant expression (`stitch.py`, `REJECTED`).
      -- Should one arrive in owner mode, it is reported, not elaborated across runs.
      if C.opts.owners.isSome && !(Conditions.instrItems init).isEmpty then
        throw s!"{f.loc.start}-{f.loc.stop}: not lowered yet: a conditional in a global initializer under owner scopes (module lane)"
      let env := st.env
      let ((ty, code), _) ← liftDiag <| Elab.run env do
        -- An annotated global's initializer is typed in check position against the
        -- annotation, as a `let` binding's is.
        let (i', ity) ← match typ with
          | some t => do
            let it ← resolveValType f.loc t
            pure (← elabCheckedWith C.cfg it init, it)
          | none => do
            let i' ← elabWith C.cfg init
            pure (i', ← resolveOmitted f.loc (← one i'))
        let store := (← get).store
        if let .error e := Check.constant ⟨store, {}⟩ (env.globals.map fun (g, m, _) => (g, m)) i' then
          fail f.loc e
        match ((lowerWith C.lanes i').run ⟨store, C.info⟩).run {} with
        | .ok (code, _) => pure ((typ.getD ity.toValType), code)
        | .error e => fail f.loc e
      let guarded ← guardedExportFields .global n.desc attrs
      st := { st with
        env := { env with globals := env.globals ++ [(n.desc, mutable, ty)] }
        defined := st.defined ++ [((n.desc, mutable, ty), C.path)]
        out := st.out ++ [.global (some n.desc) (globalType remap mutable ty) code (← exports n.desc attrs)] ++ guarded }
    | .tag n typ sign attrs =>
      let guarded ← guardedExportFields .tag n.desc attrs
      st := { st with out := st.out ++ [.tag (some n.desc) (typ.map (index remap), sign.map (funcType remap))
        (← exports n.desc attrs)] ++ guarded }
    | .memory n a l p sh data attrs =>
      -- Without limits, the minimum covers the data at literal offsets.
      let limits := match l with
        | some _ => limitsOf a l p sh
        | none =>
          { min := deriveMinPages p (data.map fun d => (literalOffset d.offset, d.init)), max := none,
            addressType := addrType a, pageSizeLog2 := p, shared := sh }
      let guarded ← guardedExportFields .memory n.desc attrs
      st := { st with out := st.out ++ [.memory (some n.desc) limits none (← exports n.desc attrs)] ++ guarded }
      -- Its data segments follow it, typed with the globals declared so far.
      st := { st with out := st.out ++ (← segmentFields st.env C.cfg C.lanes C.info f) }
    | .table n a rt l init attrs =>
      checkTableLimits a l
      if init.isNone && !rt.nullable then
        throw "A table with a non-nullable element type must have an initializer."
      -- A table initializer may read only the imported globals.
      let init ← match init with
        | none => pure Text.TableInit.default
        | some e => do
          pure (.expr (← constExpr { st.env with globals := C.env0.globals } C.cfg C.lanes C.info (.ref rt) e))
      let guarded ← guardedExportFields .table n.desc attrs
      st := { st with out := st.out ++ [.table (some n.desc) ⟨limitsOf a l none false, refType remap rt⟩ init
        (← exports n.desc attrs)] ++ guarded }
    | .data .. | .elem .. =>
      -- Typed in order: offsets and initializers see the globals declared before them,
      -- as upstream (a later global is unbound).
      st := { st with out := st.out ++ (← segmentFields st.env C.cfg C.lanes C.info f) }
    | .import_ md d =>
      let (desc, kind) := importDesc remap d.desc
      let imp : Text.ModuleField :=
        .import_ (← wasmName "an import module name" md.desc) (← importName d.desc) (some d.desc.id.desc) desc (← exports d.desc.id.desc d.desc.attributes)
      st := { st with out := st.out ++ [imp] ++ startFields d.desc.id.desc d.desc.attributes ++
        (← guardedExportFields kind d.desc.id.desc d.desc.attributes) }
    | .importGroup md ds =>
      if C.opts.compactImports && ds.length ≥ 2 then
        let items ← ds.mapM fun d => do
          return ((← importName d.desc), some d.desc.id.desc, (importDesc remap d.desc).1)
        let siblings ← ds.flatMapM fun d => do
          let k := (importDesc remap d.desc).2
          return (← inlineExportFields k d.desc.id.desc d.desc.attributes) ++
            startFields d.desc.id.desc d.desc.attributes ++
            (← guardedExportFields k d.desc.id.desc d.desc.attributes)
        st := { st with out := st.out ++ [.importGroup1 (← wasmName "an import module name" md.desc) items] ++ siblings }
      else
        let mut imps := []
        let mut sibs := []
        for d in ds do
          let (desc, kind) := importDesc remap d.desc
          imps := imps ++ [Text.ModuleField.import_ (← wasmName "an import module name" md.desc) (← importName d.desc) (some d.desc.id.desc)
            desc (← exports d.desc.id.desc d.desc.attributes)]
          sibs := sibs ++ startFields d.desc.id.desc d.desc.attributes ++
            (← guardedExportFields kind d.desc.id.desc d.desc.attributes)
        st := { st with out := st.out ++ imps ++ sibs }
    | .moduleAnnotation attrs =>
      -- A module-wide fact cannot sit in a branch (upstream's
      -- `feature_declaration_in_conditional`, `module_name_in_conditional`).
      if C.inBranch then
        for a in attrs do
          if a.name == "feature" then
            throw "A '#![feature = \"…\"]' declaration states a fact about the whole module and must appear at the top level, not inside a conditional."
          if a.name == "module" then
            throw "A '#![module = \"…\"]' name annotation applies to the whole module and must appear at the top level, not inside a conditional."
      else if st.name.isNone then st := { st with name := ← moduleName attrs }
    | .conditional c th el =>
      -- `Module_if_annotation`. Each branch is lowered in its own scope, from the state
      -- before the conditional, with its own declarations first, as its owner run types
      -- it upstream (`Cond_plan`). The code after it sees both branches' declarations,
      -- the then-branch's first, as upstream's primary run prefers then-branches; the
      -- pipeline then validates that stitched output in every configuration
      -- (`Pipeline.checkStitchedCommuting`).
      let inBranch (env : ModuleEnv) (sel : Selection) (side : Bool)
          (imports : List (String × Bool × ValType)) : FieldCtx :=
        { C with inBranch := true, info := typeInfo env.types, selection := sel, scopeImports := imports
                 path := C.path ++ [(f.loc, side)]
                 run := ((C.opts.owners.bind (·.ownerRun f.loc side)).getD C.run) }
      let ownerGlobals (sel : Selection) (defined : List ((String × Bool × ValType) × List (Loc × Bool))) :=
        ownerGlobalsOf C.module_ sel defined
      -- With owner scopes, a branch is typed in its owner run's environment (the
      -- declarations of the branches that run selects), keeping the globals so far.
      let scope (side : Bool) (fs : List (Located (ModuleField Loc))) :
          Except String (ModuleEnv × Selection × List (String × Bool × ValType)) := do
        match C.opts.owners with
        | some os => match os.owner f.loc side with
          | some sel =>
            let (_, env) ← collectEnv (flattenSelected sel C.module_)
            pure ({ env with globals := rollingGlobals env.globals sel st.defined, selection := sel }, sel, env.globals)
          -- With owner scopes, never fall back to another scope (`Pipeline.ownerScopes?`
          -- checks the plan is complete; this is the lowering's own guard).
          | none => throw s!"{f.loc.start}-{f.loc.stop}: not lowered yet: a branch without an owner run (module lane)"
        | none => pure (← branchScope st.env.types fs st.env, C.selection, C.scopeImports)
      -- A partial reference lowering leaves a side off its run's path as a hole.
      let isHole (side : Bool) : Bool := match C.opts.owners with
        | some os => os.partialRef && (os.owner f.loc side).isNone
        | none => false
      let stT ← if isHole true then pure { st with out := [], prov := [] } else do
        let (envT, selT, impT) ← scope true th.desc
        lowerFields (inBranch envT selT true impT) th.desc { st with out := [], prov := [], env := envT }
      let stE ← el.mapM fun e => do
        if isHole false then pure { st with out := [], prov := [] } else do
        let (envE, selE, impE) ← scope false e.desc
        lowerFields (inBranch envE selE false impE) e.desc { st with out := [], prov := [], env := envE }
      let own (side : Bool) : Option Nat := C.opts.owners.bind (·.ownerRun f.loc side)
      let newGlobals (s : FieldState) := s.env.globals.drop st.env.globals.length
      let newDefined (s : FieldState) := s.defined.drop st.defined.length
      let defined := st.defined ++ newDefined stT ++ ((stE.map newDefined).getD [])
      -- The code after the conditional: with owner scopes, the globals the current run's
      -- selection holds; otherwise both sides' new globals.
      let globals ← match C.opts.owners with
        | some _ => ownerGlobals C.selection defined
        | none => pure (st.env.globals ++ newGlobals stT ++ ((stE.map newGlobals).getD []))
      st := { st with
        env := { st.env with globals }
        defined
        out := st.out ++ [.moduleIf (cond c) stT.out (stE.map (·.out))]
        prov := st.prov ++ [.cond (own true, stT.prov) (stE.map fun s => (own false, s.prov))]
        provComplete := st.provComplete && stT.provComplete && ((stE.map (·.provComplete)).getD true) }
    -- Provenance (owner mode only): a conditional records its own piece; any other field,
    -- one piece per field it emitted, owned by this scope's run (a function's own field
    -- with its statement-level conditionals, from the plan's items).
    if C.opts.owners.isSome && !(f.desc matches .conditional ..) then
      let added := st.out.length - n0
      let ownerRun : Loc → Bool → Option Nat := match C.opts.owners with
        | some os => os.ownerRun
        | none => fun _ _ => none
      let pieces : List Pipeline.Provenance.Piece := match f.desc with
        | .func _ _ _ (_, body) _ =>
          if added == 0 then [] else
          .func C.run (stmtNodes ownerRun (body.flatMap Conditions.instrItems)) ::
            List.replicate (added - 1) (.leaf C.run)
        | _ => List.replicate added (.leaf C.run)
      let emitted := st.out.drop n0
      st := { st with prov := st.prov ++ pieces
                      provComplete := st.provComplete && !(emitted.any (· matches .moduleIf ..)) }
  return st

/-- `lowerModule` with its provenance (`Pipeline.Provenance`, one piece per field) and
whether that provenance is complete: false when `reorderGuarded` changed the field order
(its moved imports are not accounted for). -/
def lowerModuleProv (m : Module Loc) (opts : ModuleOptions := {}) :
    Except String (Text.Module × List Pipeline.Provenance.Piece × Bool) := do
  let m ← expandSplices m
  Check.checkModule m
  -- Declarations inside conditional branches belong to the module-wide environment.
  let flat := flattenConditionals m
  let conditional := hasConditionalField m
  let (types, env0) ← collectEnv flat
  let declared := declaresCustomDescriptors m
  let cli := (opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)
  let cd := customDescriptorsOn m opts
  Check.checkFeatures m declared (cli == some false) cd
  -- With owner scopes, statement-level `#[if]`s are elaborated by owner replay (in the
  -- `.func` case of `lowerFields`).
  let cfg := configWith (funcRefsOf flat cd) cd
  -- The gc lowering reads the element-segment names and the `describes` clauses.
  let L : GC.LEnv :=
    { elems := env0.elems.map (·.1)
      describes := types.filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) }
  let lanesL := Lower.lanesWith L
  -- `struct_field_names`: the declared field names of each struct type.
  let info : TypeInfo := typeInfo types
  let remap : String → String := id
  -- With owner scopes, the code outside every branch is typed in the primary run's
  -- environment: the declarations of the branches it selects.
  let (envOut, selOut) ← match opts.owners with
    | some os => do
      let (_, e) ← collectEnv (flattenSelected os.primary m)
      pure ({ e with selection := os.primary }, os.primary)
    | none => pure (env0, fun _ => none)
  let C : FieldCtx := { types, env0, cfg, lanes := lanesL, info, opts, module_ := m, selection := selOut,
                        scopeImports := envOut.globals,
                        run := (opts.owners.map (·.topRun)).getD 0 }
  -- Two passes, as upstream types every global before any function body: the first
  -- types the globals only (in order, each initializer seeing the globals before it);
  -- the second lowers everything, a function body seeing all of them.
  let pre ← lowerFields { C with globalsOnly := true } m { env := envOut }
  let C := { C with allDefined := pre.defined, allGlobals := pre.env.globals }
  let st ← lowerFields C m { env := envOut }
  let mut out := st.out
  let sigs := flat.flatMap fun f => match f.desc with
    | .func n none (some sg) _ _ => [(n.desc, sg)]
    | .import_ _ d => importSig d.desc
    | .importGroup _ ds => ds.flatMap (importSig ·.desc)
    | _ => []
  -- Upstream emits no declarative element segment for a module with conditionals.
  let synth := synthesizedFields remap sigs out (declare := !conditional)
  out := out ++ synth
  let feats ← featureAnnotations m
  let reordered := reorderGuarded out
  -- Provenance is complete only when `reorderGuarded` leaves the order unchanged (its
  -- own test, exact, no rendering); features and synthesized fields belong to the top
  -- level's run and are compared field by field with that run's reference.
  -- Only owner mode uses the provenance: without owner scopes, neither it nor the reorder
  -- test is computed.
  let sameOrder := opts.owners.isSome && !reorderGuardedNeeded out
  let top := C.run
  let prov := feats.map (fun _ => Pipeline.Provenance.Piece.leaf top) ++ st.prov ++
    synth.map (fun _ => Pipeline.Provenance.Piece.leaf top)
  return ({ name := st.name, fields := feats ++ reordered }, prov,
    sameOrder && st.provComplete && prov.length == feats.length + out.length)

/-- `module_`: elaborate and lower a whole module. -/
def lowerModule (m : Module Loc) (opts : ModuleOptions := {}) : Except String Text.Module :=
  (lowerModuleProv m opts).map (·.1)

end Silmaril.Wasm.Wax.Full.Lower
