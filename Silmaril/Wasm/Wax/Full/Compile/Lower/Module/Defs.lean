module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.DeclaredFeatures.Defs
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
  /-- Phase B's forced runs (`Conditions.Plan.forced`): the only runs whose replayed body
  may fail its end-of-body check. None by default, so a failure fails closed. -/
  forced : Nat → Bool := fun _ => false

/-- Module options: `-X compact-import-section`, and the `-X` features the lanes read
(`custom-descriptors`). -/
structure ModuleOptions where
  compactImports : Bool := false
  features : List (Full.Feature × Bool) := []
  /-- When set, each branch is typed in its owner run's environment and the code outside
  branches in the primary run's, instead of the union with `branchScope`. -/
  owners : Option OwnerScopes := none
  /-- Record the configuration forms, for the check of a module with open conditionals
  (`Pipeline.checkConfigurations`, on specializations, which hold no field-level
  conditional: a conditional field's branches' forms are not kept): each function body's
  struct field accesses (`FieldForm`), and the conditional-alias literals and casts of
  each function body and global initializer (`AliasForm`). Off by default; it changes no
  output. -/
  collectForms : Bool := false
  /-- With `collectForms`: the value-type aliases the original module defines under a
  conditional annotation (upstream's `conditional_alias`), whose literals and casts
  `AliasForm` records. -/
  conditionalAliases : List String := []

/-- The form a struct field access takes in one lowering (upstream's `Field_form`, from
`record_configuration_forms`): the access's source span (its `struct.get`/`struct.set`
node, the key across configurations), the field's name, the receiver's declared struct
type and the field's numeric position in that type (its first field of that name, `..`
splices expanded). -/
structure FieldForm where
  span : Nat × Nat
  field : String
  typeName : String
  index : Nat
  deriving Repr, BEq, Inhabited

/-- The form a literal or a cast typed by a conditional alias takes in one lowering
(upstream's `Literal_form` and `Cast_form`): the key span (the literal's, or the cast's),
the span reported (a negated literal is reported whole), whether it is a cast, the alias,
and the value type it lowers to here (identifier locations erased). -/
structure AliasForm where
  span : Nat × Nat
  at_ : Nat × Nat
  cast : Bool
  aliasName : String
  typ : ValType
  deriving Repr, BEq, Inhabited

/-- The literals and casts of a typed body typed by one of `aliases`, in tree order
(`Conditions.instrChildren`): an integer, float or `null` literal whose type carries such
an alias (a negated integer or float literal keyed by the literal and reported whole),
and a cast to such an alias, with the type it lowers to, unless its operand's type already
carries that alias (the identity, as upstream's ascription). -/
partial def aliasForms (t : Typing) (aliases : List String) (is : List TypedInstr) : List AliasForm :=
  is.flatMap go
where
  sp (l : Loc) : Nat × Nat := (l.start, l.stop)
  literal (i : TypedInstr) (at_ : Loc) : List AliasForm :=
    match t.inferred? i with
    | some (.valtype ⟨typ, some a⟩) =>
      if aliases.contains a then [{ span := sp i.info.loc, at_ := sp at_, cast := false, aliasName := a, typ := typ.noLoc }]
      else []
    | _ => []
  /-- A negated integer or float literal: its literal operand. -/
  negLiteral? (i : TypedInstr) : Option TypedInstr :=
    match i.desc with
    | .unOp op l => match op.desc, l.desc with
      | .neg, .int _ | .neg, .float _ => some l
      | _, _ => none
    | _ => none
  go (i : TypedInstr) : List AliasForm :=
    -- A negated literal is one form, keyed by the literal and reported whole; the literal
    -- (which has no operands) is not visited again.
    if let some l := negLiteral? i then literal l i.info.loc else
    let own := match i.desc with
      | .int _ | .float _ | .null => literal i i.info.loc
      -- A cast to the alias of a value already of the alias's type is the identity in
      -- every configuration (upstream makes it an ascription), so it is not a form.
      | .cast v (.valtype (.alias a)) =>
        let identity := match t.inferred? v with
          | some (.valtype ⟨_, some a'⟩) => a' == a.desc
          | _ => false
        if aliases.contains a.desc && !identity then
          match t.valType? i with
          | some typ => [{ span := sp i.info.loc, at_ := sp i.info.loc, cast := true, aliasName := a.desc, typ := typ.noLoc }]
          | none => []
        else []
      | _ => []
    own ++ (Conditions.instrChildren i.desc).flatMap go

/-- The field accesses of a typed body, in tree order (`Conditions.instrChildren`, every
operand and body): each `structGet`/`structSet` whose receiver has a declared type
(`ref $t` or exact) that is a struct with the field. As upstream, an access whose
receiver is not such a type (an abstract heap type, or a method dispatch on a value
without that field) records nothing. -/
partial def fieldForms (t : Typing) (is : List TypedInstr) : List FieldForm :=
  is.flatMap go
where
  go (i : TypedInstr) : List FieldForm :=
    let own := match i.desc with
      | .structGet v f | .structSet v f _ => form v f i.info.loc
      | _ => []
    own ++ (Conditions.instrChildren i.desc).flatMap go
  form (v : TypedInstr) (f : Ident) (loc : Loc) : List FieldForm :=
    match t.valType? v with
    | some (.ref ⟨_, .type_ x⟩) | some (.ref ⟨_, .exact x⟩) =>
      match (t.info.structFields x.desc).bind (·.findIdx? (· == f.desc)) with
      | some k => [{ span := (loc.start, loc.stop), field := f.desc, typeName := x.desc, index := k }]
      | none => []
    | _ => []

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

mutual

/-- Flatten `(@if …)` fields into guarded leaves, numbering the nodes from `next`. -/

def flattenGuarded : List Text.ModuleField → Guard → Nat →
    List (Guard × Text.ModuleField) × Nat
  | [], _, next => ([], next)
  | f :: fs, guard, next =>
    let (head, next) := flattenGuardedField f guard next
    let (tail, next) := flattenGuarded fs guard next
    (head ++ tail, next)
termination_by structural fs => fs

def flattenGuardedField : Text.ModuleField → Guard → Nat →
    List (Guard × Text.ModuleField) × Nat
  | .moduleIf c th el, guard, next =>
    let node := next
    let (thenFields, next) := flattenGuarded th (guard ++ [(node, c, true)]) (next + 1)
    let (elseFields, next) := match el with
      | some fields => flattenGuarded fields (guard ++ [(node, c, false)]) next
      | none => ([], next)
    (thenFields ++ elseFields, next)
  | f, guard, next => ([ (guard, f) ], next)
termination_by structural f => f

end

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
function bodies (`elem_declare`). A reference to `<func:f>` first reuses a declared type
of the same shape where upstream's `make_type_remap` does (`Reuse`): only for a
parameterless signature, since the reuse key keeps each parameter's annotation, so
`type ft = fn(x: i32) -> i32` does not replace `<func:id>`, while `type t = fn() -> i32`
replaces `<func:get>`. An unreused one is emitted when an instruction refers to it
(`typeRefs`) or a value type of a function (type use, parameters, results, locals), a
global, a table or an element segment does (`fieldTypeRefs`), at any depth of `(@if …)`.
Imports, tags and type definitions are not visited: a synthesized name cannot be written
there. -/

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

/-- The instructions of one text field that is not a `moduleIf`. -/
def fieldInstrsLeaf : Text.ModuleField → List TInstr
  | .func _ _ _ body _ _ => preorderList body
  | .global _ _ init _ => preorderList init
  | .table _ _ (.expr e) _ => preorderList e
  | .elem _ _ init mode =>
    init.flatMap preorderList ++ match mode with | .active _ off => preorderList off | _ => []
  | .data _ _ (.active _ off) => preorderList off
  | _ => []

/-! `fieldInstrs` and `fieldTypeRefs` walk nested `moduleIf` fields by mutual structural
recursion, prepending to an accumulator and reversing once, as `flattenConditionals`
does: they are total and reduce in the kernel, and every step along a field list is a
tail call. Their former one-pass equations are `fieldInstrs_eq` and `fieldTypeRefs_eq`
(`Module.Thms`). -/

mutual

/-- `fieldInstrs`, reversed, onto `acc`. -/
def fieldInstrsRev : Text.ModuleField → List TInstr → List TInstr
  | .moduleIf _ th el, acc => fieldInstrsOptListRev el (fieldInstrsListRev th acc)
  | f, acc => (fieldInstrsLeaf f).reverseAux acc
termination_by structural f => f

def fieldInstrsListRev : List Text.ModuleField → List TInstr → List TInstr
  | [], acc => acc
  | f :: fs, acc => fieldInstrsListRev fs (fieldInstrsRev f acc)
termination_by structural fs => fs

def fieldInstrsOptListRev : Option (List Text.ModuleField) → List TInstr → List TInstr
  | none, acc => acc
  | some fs, acc => fieldInstrsListRev fs acc
termination_by structural o => o

end

/-- The instructions of a text field's bodies and initializers. -/
def fieldInstrs (f : Text.ModuleField) : List TInstr := (fieldInstrsRev f []).reverse

/-- `ref.func` targets in a list of instructions. -/
def refFuncs (is : List TInstr) : List String :=
  is.filterMap fun | .refFunc (.id f) => some f | _ => none

/-- `make_type_remap` for the synthesized function types (`to_wasm.ml`): a reference to
`<func:f>` is rewritten to a declared type with the same reuse key (`reuse_key`) in
scope, if any; otherwise it is kept, and emitted as an extra type. The key is the
definition as written, with each alias defined outside every conditional replaced by the
type it stands for and each one defined under a conditional kept by name. Upstream's key
keeps each parameter's annotation (its name and location), so a function type with a
parameter never matches another: only a final, parameterless function type without a
supertype or descriptor is reused, by its results. A member of a `rec` group of several
types is in the scope too, as upstream's: upstream reuses it and then rejects the module,
since that type is not the function's own ("Type mismatch: this produces a value of type
'(ref (func …))', but type '(ref $b)' is expected"). Such a reference is mapped to
`recSentinel b`, and `lowerModuleAll` reports the module unsupported when any lowered
field refers to one: not accepted, not upstream's message. A name declared with several
inline signatures (same-name functions in disjoint branches) resolves, with owner scopes,
with the function the scope's run selects (`visibleSigs`), as each owner run types
`<func:f>` upstream; without them it is not reused (the heuristic lowering is unchanged).
`<string>` and other names are unchanged.

The scope (`collect_reuse_types`): the top-level types, where of several of the same
shape the last is reused (upstream folds them in reverse and keeps the first it meets);
inside a conditional branch, that branch's own types first (not those of branches nested
in it), where the first of a shape is reused (each is pushed, shadowing), then the
enclosing scope. -/
structure Reuse where
  /-- The reuse key of `<func:f>`'s type, from its inline signature. -/
  sigKey : String → Option (List ValType) := fun _ => none
  /-- Keys to declared type names (and whether each is a member of a `rec` group of
  several types), innermost scope first. -/
  scope : List (List ValType × String × Bool) := []
  /-- The plain aliases (defined outside every conditional), expanded in keys. -/
  plain : List (String × ValType) := []
  /-- With owner scopes: the inline signatures of the functions the current scope's run
  selects (its selection flattened), one per name; they decide alone. -/
  visibleSigs : Option (List (String × FuncType)) := none

namespace Reuse

/-- The key of a parameterless function type: its results, plain aliases expanded. -/
partial def key (plain : List (String × ValType)) (f : FuncType) : Option (List ValType) :=
  let rec expand (fuel : Nat) (t : ValType) : ValType := match fuel, t with
    | fuel + 1, .alias a => match plain.lookup a.desc with
      | some d => expand fuel d
      | none => .alias ⟨a.desc, ⟨0, 0⟩⟩
    | _, t => t.noLoc
  if f.params.isEmpty then some (f.results.map (expand (plain.length + 1))) else none

/-- The reusable types declared directly in `fs`, in source order, each with whether it is
a member of a `rec` group of several types. -/
def entries (plain : List (String × ValType)) (fs : List (Located (ModuleField Loc))) :
    List (List ValType × String × Bool) :=
  fs.flatMap fun f => match f.desc with
    | .type_ r => r.filterMap fun
      | ⟨(n, { typ := .func ft, supertype := none, final := true, descriptor := none, describes := none }), _⟩ =>
        (key plain ft).map (·, n.desc, r.length > 1)
      | _ => none
    | _ => []

/-- The top-level scope of a module (the last of a shape first). -/
def top (m : Module Loc) (sigs : List (String × FuncType)) : Reuse :=
  let plain := m.filterMap fun f => match f.desc with
    | .typeAlias n t => some (n.desc, t)
    | _ => none
  { sigKey := fun f => match sigs.filter (·.1 == f) with
      | [(_, sg)] => key plain sg
      | _ => none
    scope := (entries plain m).reverse, plain }

/-- The inline signatures of the functions declared directly in `fs` (defined or
imported). -/
def sigsOf (fs : List (Located (ModuleField Loc))) : List (String × FuncType) :=
  fs.flatMap fun f => match f.desc with
    | .func n none (some sg) _ _ => [(n.desc, sg)]
    | .import_ _ d => imp d.desc
    | .importGroup _ ds => ds.flatMap (imp ·.desc)
    | _ => []
where
  imp (d : ImportDecl) : List (String × FuncType) := match d.kind with
    | .func none (some sg) _ => [(d.id.desc, sg)]
    | _ => []

/-- Entering a conditional branch: its own types first (the first of a shape first), and,
with owner scopes, the signatures its run sees. -/
def enter (R : Reuse) (fs : List (Located (ModuleField Loc)))
    (visible : Option (List (String × FuncType))) : Reuse :=
  { R with scope := entries R.plain fs ++ R.scope, visibleSigs := visible }

/-- The name a reference to a `rec` group member would take (never a declared name). -/
def recSentinel (b : String) : String := s!"<rec-reuse:{b}>"

/-- The remapping (`make_type_remap`), for `<func:f>` names. -/
def remap (R : Reuse) (nm : String) : String :=
  if nm.startsWith "<func:" then
    let f := ((nm.drop 6).dropEnd 1).toString
    match (match R.visibleSigs with
      | some vs => (vs.lookup f).bind (key R.plain)
      | none => R.sigKey f) with
    | some k => match R.scope.lookup k with
      | some (b, false) => b
      | some (b, true) => recSentinel b
      | none => nm
    | none => nm
  else nm

end Reuse

/-- The type names the value types of one text field that is not a `moduleIf` refer to. -/
def fieldTypeRefsLeaf : Text.ModuleField → List String
  | .func _ (t, sig) locals _ _ _ =>
    (match t with | some (.id n) => [n] | _ => []) ++
      ((sig.map fun f => f.params.toList.flatMap (valRef ·.2) ++ f.results.toList.flatMap valRef).getD []) ++
      locals.flatMap (valRef ·.2)
  | .global _ g _ _ => valRef g.typ
  | .table _ tt _ _ => heapRef tt.reftype.typ
  | .elem _ rt _ _ => heapRef rt.typ
  | _ => []

mutual

/-- `fieldTypeRefs`, reversed, onto `acc`. -/
def fieldTypeRefsRev : Text.ModuleField → List String → List String
  | .moduleIf _ th el, acc => fieldTypeRefsOptListRev el (fieldTypeRefsListRev th acc)
  | f, acc => (fieldTypeRefsLeaf f).reverseAux acc
termination_by structural f => f

def fieldTypeRefsListRev : List Text.ModuleField → List String → List String
  | [], acc => acc
  | f :: fs, acc => fieldTypeRefsListRev fs (fieldTypeRefsRev f acc)
termination_by structural fs => fs

def fieldTypeRefsOptListRev : Option (List Text.ModuleField) → List String → List String
  | none, acc => acc
  | some fs, acc => fieldTypeRefsListRev fs acc
termination_by structural o => o

end

/-- The type names a field's value types refer to (not its instructions'): a function's
type use, parameters, results and locals, a global's, table's or element segment's type. -/
def fieldTypeRefs (f : Text.ModuleField) : List String := (fieldTypeRefsRev f []).reverse

/-- `extra_types` and `elem_declare` for the lowered fields. `sigs` gives each function
declared with an inline signature. -/
def synthesizedFields (remap : String → String) (sigs : List (String × FuncType))
    (fields : List Text.ModuleField) (declare : Bool := true) : List Text.ModuleField :=
  -- A synthesized type is emitted when an instruction or a field's value type refers to
  -- it (`fieldTypeRefs`: a global's or a local's, say), as upstream's `make_type_remap`
  -- records it at each reference. The order is the reference's hash-table traversal.
  -- Both lists come out in the reference's hash-table traversal order (`HashOrder`).
  let referenced := HashOrder.foldOrder ((fields.flatMap fun f =>
    fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs).filter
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

/-! ### Flattening conditionals

Both flattenings walk the nested field lists by mutual structural recursion, in the
pattern of `Conditions.occField`, so they are total and reduce in the kernel. The walk
prepends to an accumulator and reverses once: every step along a field list is a tail
call, so the compiled code's stack depth is the nesting depth of conditionals, not the
length of a list (as with the one-pass `List.flatMap` it replaces). The defining
equations (`flattenConditionals_eq`, `flattenSelected_eq`, in `Module.Thms`) are that
one-pass definition. -/

mutual

/-- `flattenConditionals`, reversed, onto `acc`. -/
def flattenConditionalsRev :
    List (Located (ModuleField Loc)) → List (Located (ModuleField Loc)) →
      List (Located (ModuleField Loc))
  | [], acc => acc
  | f :: fs, acc => flattenConditionalsRev fs (flattenConditionalsLocatedRev f acc)
termination_by structural fs => fs

def flattenConditionalsLocatedRev :
    Located (ModuleField Loc) → List (Located (ModuleField Loc)) →
      List (Located (ModuleField Loc))
  | ⟨d, l⟩, acc => flattenConditionalsFieldRev l d acc
termination_by structural f => f

/-- A field at location `l`: a conditional's branches, flattened, else the field itself. -/
def flattenConditionalsFieldRev (l : Loc) :
    ModuleField Loc → List (Located (ModuleField Loc)) → List (Located (ModuleField Loc))
  | .conditional _ th el, acc =>
    flattenConditionalsOptBlockRev el (flattenConditionalsBlockRev th acc)
  | d, acc => ⟨d, l⟩ :: acc
termination_by structural d => d

def flattenConditionalsBlockRev :
    Located (List (Located (ModuleField Loc))) → List (Located (ModuleField Loc)) →
      List (Located (ModuleField Loc))
  | ⟨fs, _⟩, acc => flattenConditionalsRev fs acc
termination_by structural b => b

def flattenConditionalsOptBlockRev :
    Option (Located (List (Located (ModuleField Loc)))) → List (Located (ModuleField Loc)) →
      List (Located (ModuleField Loc))
  | none, acc => acc
  | some b, acc => flattenConditionalsBlockRev b acc
termination_by structural o => o

end

/-- The fields of a module with every conditional's branches spliced in place. -/
def flattenConditionals (fs : List (Located (ModuleField Loc))) : List (Located (ModuleField Loc)) :=
  (flattenConditionalsRev fs []).reverse

mutual

/-- `flattenSelected`, reversed, onto `acc`. -/
def flattenSelectedRev (sel : Selection) :
    List (Located (ModuleField Loc)) → List (Located (ModuleField Loc)) →
      List (Located (ModuleField Loc))
  | [], acc => acc
  | f :: fs, acc => flattenSelectedRev sel fs (flattenSelectedLocatedRev sel f acc)
termination_by structural fs => fs

def flattenSelectedLocatedRev (sel : Selection) :
    Located (ModuleField Loc) → List (Located (ModuleField Loc)) →
      List (Located (ModuleField Loc))
  | ⟨d, l⟩, acc => flattenSelectedFieldRev sel l d acc
termination_by structural f => f

/-- A field at location `l`: a conditional's selected branch, flattened (nothing when the
selection does not reach it), else the field itself. -/
def flattenSelectedFieldRev (sel : Selection) (l : Loc) :
    ModuleField Loc → List (Located (ModuleField Loc)) → List (Located (ModuleField Loc))
  | .conditional _ th el, acc => match sel l with
    | some true => flattenSelectedBlockRev sel th acc
    | some false => flattenSelectedOptBlockRev sel el acc
    | none => acc
  | d, acc => ⟨d, l⟩ :: acc
termination_by structural d => d

def flattenSelectedBlockRev (sel : Selection) :
    Located (List (Located (ModuleField Loc))) → List (Located (ModuleField Loc)) →
      List (Located (ModuleField Loc))
  | ⟨fs, _⟩, acc => flattenSelectedRev sel fs acc
termination_by structural b => b

def flattenSelectedOptBlockRev (sel : Selection) :
    Option (Located (List (Located (ModuleField Loc)))) → List (Located (ModuleField Loc)) →
      List (Located (ModuleField Loc))
  | none, acc => acc
  | some b, acc => flattenSelectedBlockRev sel b acc
termination_by structural o => o

end

/-- The fields a run's selection keeps: each conditional it reaches replaced by the
selected branch's fields, one it does not reach dropped. -/
def flattenSelected (sel : Selection) (fs : List (Located (ModuleField Loc))) :
    List (Located (ModuleField Loc)) :=
  (flattenSelectedRev sel fs []).reverse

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
  /-- The declared types a synthesized function type reuses here (`Reuse`). -/
  reuse : Reuse := {}
  /-- The elaboration configuration of a run, from its fields (selection flattened): each
  function name's reference type is the declaration that run sees (`funcRefsOf`), a named
  type kept by name. Used with owner scopes; without them, `cfg` is the module's. -/
  cfgOf : List (Located (ModuleField Loc)) → Config := fun _ => configWith []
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
  /-- With `collectForms`, the field accesses of the function bodies lowered so far, one
  batch per body, latest first (flattened once, in order, by `lowerModuleAll`). -/
  formBatches : List (List FieldForm) := []
  /-- Likewise, the literals and casts typed by a conditional alias (`AliasForm`) of the
  function bodies and global initializers (second pass only). -/
  aliasBatches : List (List AliasForm) := []

mutual

/-- Lower a list of located fields in source order. -/
def lowerFieldsRec : List (Located (ModuleField Loc)) → FieldState → FieldCtx →
    Except String FieldState
  | [], st, _C => pure st
  | f :: fs, st, C => do
    let st ← lowerLocatedRec f st C
    lowerFieldsRec fs st C
termination_by structural fs => fs

/-- Expose a located field before lowering its syntax constructor. -/
def lowerLocatedRec : Located (ModuleField Loc) → FieldState → FieldCtx →
    Except String FieldState
  | ⟨d, l⟩, st, C => lowerField ⟨d, l⟩ l d st C
termination_by structural f => f

/-- Lower one located field. -/
def lowerField (f : Located (ModuleField Loc)) (_l : Loc) :
    ModuleField Loc → FieldState → FieldCtx → Except String FieldState
  | d, st0, C => do
    -- Synthesized type names reuse a declared type where upstream does (`synthesizedReuse`).
    let remap : String → String := C.info.remap
    let mut st := st0
    let n0 := st.out.length
    match d with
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
          | none =>
            let later := C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g))
            pure { st.env with globals := st.env.globals ++ later }
        -- Owner replay: with owner scopes, a body holding statement-level conditionals is
        -- elaborated once per run that owns one of its branches, and last by the run owning
        -- this scope, each in its own environment and along its own path; every branch is
        -- taken from its owner run's elaboration (`Elab.Config.replay`). Runs are replayed
        -- in decreasing order: a nested branch's owner is never earlier than its enclosing
        -- branch's, and this scope's run is the earliest to reach the body.
        let items := body.flatMap Conditions.instrItems
        -- With owner replay, each run's synthesized-type remap, for the statement sides it
        -- owns (`TypeInfo.sideRemap`).
        let mut runRemaps : List (Nat × (String → String)) := []
        let (typed, store) ← match C.opts.owners with
          | some os =>
            if items.isEmpty then liftDiag (Elab.run fenv (elabFuncWith C.cfg params s.results body f.loc label))
            else do
              let owners := ((Conditions.branches items).filterMap fun (k, side) => os.ownerRun k side).eraseDups
              let others := (owners.filter (· != C.run)).mergeSort (· ≥ ·)
              let mut envs : List (Nat × ModuleEnv × Config) := []
              for r in others do
                let sel := os.runSelection r
                let run := flattenSelected sel C.module_
                let (_, e) ← match collectEnv run with
                  | .ok r => pure r
                  | .error msg => throw s!"{f.loc.start}-{f.loc.stop}: not lowered yet: the environment of owner run {r} cannot be collected: {msg} (module lane)"
                -- The run's own rolling globals: its imports (from the environment just
                -- collected, `e.globals`) and the globals defined so far on the branches it
                -- takes, not the scope's list. The selection is collected once.
                let er : ModuleEnv := { e with globals := rollingGlobals e.globals sel C.allDefined,
                                               selection := sel, run := r, replayFinal := false }
                -- Its functions' reference types are those it sees, as its environment's, and
                -- likewise the declared types its synthesized ones reuse.
                envs := envs ++ [(r, er, C.cfgOf run)]
                runRemaps := runRemaps ++
                  [(r, ({ C.reuse with visibleSigs := some (Reuse.sigsOf run) } : Reuse).remap)]
              envs := envs ++ [(C.run, { fenv with run := C.run, replayFinal := true }, C.cfg)]
              let replayCfg (c : Config) : Config := { c with replay := some os.ownerRun, replayPartial := os.partialRef }
              liftDiag (Elab.run fenv do
                -- Each run starts from the function's entry state; only the inference
                -- store and the recordings carry over.
                let entry ← get
                let mut result := []
                for (r, e, cfgRun) in envs do
                  let cfgR := replayCfg cfgRun
                  let now ← get
                  set { entry with store := now.store, replayed := now.replayed, unfilled := now.unfilled }
                  -- The lowered run is checked to the end of its body, also in a partial
                  -- reference: its own path is complete, and the end types its values (a
                  -- trailing literal takes the function's result type). A run that is not
                  -- lowered is checked to the end too, and any failure, a Phase A run's
                  -- included, is the lowering's error: it fails closed. Only a forced run
                  -- (upstream's Phase B, `os.forced`), whose path may be inconsistent, may
                  -- fail its finalization alone (`elabFuncForced`); an error in its body
                  -- still fails.
                  let b ← withReader (fun _ => e) <|
                    if r != C.run && os.forced r then
                      elabFuncForced cfgR params s.results body f.loc label
                    else elabFuncWith cfgR params s.results body f.loc label
                  if r == C.run then result := b
                pure result)
          | none => liftDiag (Elab.run fenv (elabFuncWith C.cfg params s.results body f.loc label))
        let sideRemap : Loc → Bool → Option (String → String) := fun k b =>
          match C.opts.owners with
          | some os => (os.ownerRun k b).bind fun r => runRemaps.lookup r
          | none => none
        let field ← lowerFuncWith C.lanes ⟨store, { C.info with sideRemap }⟩ n typ sign typed attrs label
        let guarded ← guardedExportFields .func n.desc attrs
        st := { st with out := st.out ++ [field] ++ startFields n.desc attrs ++ guarded
                        formBatches := if C.opts.collectForms then fieldForms ⟨store, C.info⟩ typed :: st.formBatches
                          else st.formBatches
                        aliasBatches := if C.opts.collectForms && !C.opts.conditionalAliases.isEmpty then
                            aliasForms ⟨store, C.info⟩ C.opts.conditionalAliases typed :: st.aliasBatches
                          else st.aliasBatches }
    | .global n mutable typ init attrs =>
      -- Owner replay covers function bodies only. A statement-level conditional cannot
      -- reach a global initializer from Wax source: a bare `#[if]` there does not parse,
      -- and a block holding one is not a constant expression (`stitch.py`, `REJECTED`).
      -- Should one arrive in owner mode, it is reported, not elaborated across runs.
      if C.opts.owners.isSome && !(Conditions.instrItems init).isEmpty then
        throw s!"{f.loc.start}-{f.loc.stop}: not lowered yet: a conditional in a global initializer under owner scopes (module lane)"
      let env := st.env
      let ((ty, code, aforms), _) ← liftDiag <| Elab.run env do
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
        -- With `collectForms`, its conditional-alias literals (a cast to an alias is not a
        -- constant expression), in the second pass only (the first types it too).
        let aforms := if C.opts.collectForms && !C.globalsOnly && !C.opts.conditionalAliases.isEmpty
          then aliasForms ⟨store, C.info⟩ C.opts.conditionalAliases [i'] else []
        match ((lowerWith C.lanes i').run ⟨store, C.info⟩).run {} with
        | .ok (code, _) => pure ((typ.getD ity.toValType), code, aforms)
        | .error e => fail f.loc e
      let guarded ← guardedExportFields .global n.desc attrs
      st := { st with
        env := { env with globals := env.globals ++ [(n.desc, mutable, ty)] }
        defined := st.defined ++ [((n.desc, mutable, ty), C.path)]
        out := st.out ++ [.global (some n.desc) (globalType remap mutable ty) code (← exports n.desc attrs)] ++ guarded
        aliasBatches := if aforms.isEmpty then st.aliasBatches else aforms :: st.aliasBatches }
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
          (imports : List (String × Bool × ValType)) (fs : List (Located (ModuleField Loc)))
          (run : Option (List (Located (ModuleField Loc)))) : FieldCtx :=
        -- With owner scopes, `<func:f>` resolves with the function the side's run sees, and
        -- each function name's reference type is the declaration that run sees.
        let reuse := C.reuse.enter fs (run.map Reuse.sigsOf)
        { C with inBranch := true, info := { typeInfo env.types with remap := reuse.remap },
                 cfg := (run.map C.cfgOf).getD C.cfg,
                 reuse, selection := sel, scopeImports := imports
                 path := C.path ++ [(f.loc, side)]
                 run := ((C.opts.owners.bind (·.ownerRun f.loc side)).getD C.run) }
      let ownerGlobals (sel : Selection) (defined : List ((String × Bool × ValType) × List (Loc × Bool))) :=
        ownerGlobalsOf C.module_ sel defined
      -- With owner scopes, a branch is typed in its owner run's environment (the
      -- declarations of the branches that run selects), keeping the globals so far.
      -- With owner scopes, also the run's flattened selection, for the signatures and
      -- function reference types it sees (`Reuse.visibleSigs`, `FieldCtx.cfgOf`).
      let scope (side : Bool) (fs : List (Located (ModuleField Loc))) :
          Except String (ModuleEnv × Selection × List (String × Bool × ValType) ×
            Option (List (Located (ModuleField Loc)))) := do
        match C.opts.owners with
        | some os => match os.owner f.loc side with
          | some sel =>
            let run := flattenSelected sel C.module_
            let (_, env) ← collectEnv run
            pure ({ env with globals := rollingGlobals env.globals sel st.defined, selection := sel }, sel,
              env.globals, some run)
          -- With owner scopes, never fall back to another scope (`Pipeline.ownerScopes?`
          -- checks the plan is complete; this is the lowering's own guard).
          | none => throw s!"{f.loc.start}-{f.loc.stop}: not lowered yet: a branch without an owner run (module lane)"
        | none => pure (← branchScope st.env.types fs st.env, C.selection, C.scopeImports, none)
      -- A partial reference lowering leaves a side off its run's path as a hole.
      let isHole (side : Bool) : Bool := match C.opts.owners with
        | some os => os.partialRef && (os.owner f.loc side).isNone
        | none => false
      let stT ← if isHole true then pure { st with out := [], prov := [] } else do
        let (envT, selT, impT, visT) ← scope true th.desc
        lowerBlockRec th { st with out := [], prov := [], env := envT }
          (inBranch envT selT true impT th.desc visT)
      let stE ← match el with
        | none => pure none
        | some e => do
          if isHole false then pure (some { st with out := [], prov := [] }) else do
            let (envE, selE, impE, visE) ← scope false e.desc
            pure (some (← lowerBlockRec e { st with out := [], prov := [], env := envE }
              (inBranch envE selE false impE e.desc visE)))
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
    -- Provenance: a conditional records its own piece; any other field, one piece per
    -- field it emitted, owned by this scope's run (a function's own field with its
    -- statement-level conditionals, from the plan's items).
    unless d matches .conditional .. do
      let added := st.out.length - n0
      let ownerRun : Loc → Bool → Option Nat := match C.opts.owners with
        | some os => os.ownerRun
        | none => fun _ _ => none
      let pieces : List Pipeline.Provenance.Piece := match d with
        | .func _ _ _ (_, body) _ =>
          if added == 0 then [] else
          .func C.run (stmtNodes ownerRun (body.flatMap Conditions.instrItems)) ::
            List.replicate (added - 1) (.leaf C.run)
        | _ => List.replicate added (.leaf C.run)
      let emitted := st.out.drop n0
      st := { st with prov := st.prov ++ pieces
                      provComplete := st.provComplete && !(emitted.any (· matches .moduleIf ..)) }
    return st


termination_by structural f => f

/-- Lower a located conditional branch through the same structural list walker. -/
def lowerBlockRec : Located (List (Located (ModuleField Loc))) → FieldState → FieldCtx →
    Except String FieldState
  | ⟨fs, _⟩, st, C => lowerFieldsRec fs st C
termination_by structural b => b

end

/-- The production field lowerer, preserving the historical argument order. -/
def lowerFields (C : FieldCtx) (fields : List (Located (ModuleField Loc))) (st : FieldState) :
    Except String FieldState :=
  lowerFieldsRec fields st C

/-- `lowerModule` with its provenance (`Pipeline.Provenance`, one piece per field),
whether that provenance is complete (false when `reorderGuarded` changed the field order:
its moved imports are not accounted for), and, with `collectForms`, the function bodies'
field accesses (`FieldForm`) and conditional-alias literals and casts (`AliasForm`). -/
def lowerModuleAll (m : Module Loc) (opts : ModuleOptions := {}) :
    Except String (Text.Module × List Pipeline.Provenance.Piece × Bool × List FieldForm × List AliasForm) := do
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
  -- `#![feature = "compact-import-section"]` enables compact import groups as `-X` does
  -- (`apply_declared_features`), and conflicts with `-X compact-import-section=off`.
  DeclaredFeatures.checkCompactImports m opts.features
  let opts := { opts with compactImports := DeclaredFeatures.compactImportsOn m opts.compactImports }
  -- With owner scopes, statement-level `#[if]`s are elaborated by owner replay (in the
  -- `.func` case of `lowerFields`).
  let cfgOf (run : List (Located (ModuleField Loc))) : Config := configWith (funcRefsOf run cd) cd
  -- The gc lowering reads the element-segment names and the `describes` clauses.
  let L : GC.LEnv :=
    { elems := env0.elems.map (·.1)
      describes := types.filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) }
  let lanesL := Lower.lanesWith L
  -- Every inline signature, in source order (`Reuse.sigsOf`, the same extraction).
  let sigs := Reuse.sigsOf flat
  -- `struct_field_names`: the declared field names of each struct type; `make_type_remap`:
  -- a synthesized function type reuses a declared one where upstream does.
  -- With owner scopes, the top level's `<func:f>` resolves with the function the top
  -- level's run (the primary run, or a reference's run) sees.
  -- With owner scopes, the code outside every branch is typed in the primary run's
  -- environment: the declarations of the branches it selects (flattened once, for the
  -- environment and the signatures the run sees).
  let primaryRun := opts.owners.map fun os => flattenSelected os.primary m
  -- Each function name's reference type: with owner scopes, the declaration the top
  -- level's run sees (a named type by name, an inline signature as `<func:f>`); otherwise
  -- the module's first declaration.
  let cfg := cfgOf (primaryRun.getD flat)
  let reuse := { Reuse.top m sigs with visibleSigs := primaryRun.map Reuse.sigsOf }
  let info : TypeInfo := { typeInfo types with remap := reuse.remap }
  let remap : String → String := info.remap
  let (envOut, selOut) ← match opts.owners, primaryRun with
    | some os, some run => do
      let (_, e) ← collectEnv run
      pure ({ e with selection := os.primary }, os.primary)
    | _, _ => pure (env0, fun _ => none)
  let C : FieldCtx := { types, env0, cfg, cfgOf, lanes := lanesL, info, opts, module_ := m, selection := selOut, reuse,
                        scopeImports := envOut.globals,
                        run := (opts.owners.map (·.topRun)).getD 0 }
  -- Two passes, as upstream types every global before any function body: the first
  -- types the globals only (in order, each initializer seeing the globals before it);
  -- the second lowers everything, a function body seeing all of them.
  let pre ← lowerFields { C with globalsOnly := true } m { env := envOut }
  let C := { C with allDefined := pre.defined, allGlobals := pre.env.globals }
  let st ← lowerFields C m { env := envOut }
  let mut out := st.out
  -- Upstream emits no declarative element segment for a module with conditionals.
  -- A synthesized type upstream would replace by a `rec` group member: upstream then
  -- rejects the module; here it is unsupported (`Reuse.recSentinel`).
  if let some n := (out.flatMap fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs).find?
      (·.startsWith "<rec-reuse:") then
    throw s!"not lowered yet: a function's synthesized type would reuse `{((n.drop 11).dropEnd 1).toString}`, a member of a rec group; upstream reuses it and rejects the module (module lane)"
  let synth := synthesizedFields remap sigs out (declare := !conditional)
  out := out ++ synth
  let feats ← featureAnnotations m
  let reordered := reorderGuarded out
  -- Provenance is complete only when `reorderGuarded` leaves the order unchanged (its
  -- own test, exact, no rendering); features and synthesized fields belong to the top
  -- level's run and are compared field by field with that run's reference.
  let sameOrder := !reorderGuardedNeeded out
  let top := C.run
  let prov := feats.map (fun _ => Pipeline.Provenance.Piece.leaf top) ++ st.prov ++
    synth.map (fun _ => Pipeline.Provenance.Piece.leaf top)
  return ({ name := st.name, fields := feats ++ reordered }, prov,
    sameOrder && st.provComplete && prov.length == feats.length + out.length, st.formBatches.reverse.flatten,
    st.aliasBatches.reverse.flatten)

/-- `lowerModuleAll` without the configuration forms (`FieldForm`, `AliasForm`). -/
def lowerModuleProv (m : Module Loc) (opts : ModuleOptions := {}) :
    Except String (Text.Module × List Pipeline.Provenance.Piece × Bool) :=
  (lowerModuleAll m opts).map fun (t, p, c, _, _) => (t, p, c)

/-- `module_`: elaborate and lower a whole module. -/
def lowerModule (m : Module Loc) (opts : ModuleOptions := {}) : Except String Text.Module :=
  (lowerModuleProv m opts).map (·.1)

end Silmaril.Wasm.Wax.Full.Lower
