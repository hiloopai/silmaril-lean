module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.SegmentAttrs.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Typed.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Types.Defs
public import Silmaril.Wasm.Wax.Full.Options.Defs
public import Std.Data.HashSet

@[expose] public section

/-! # Module-level checks

The module-level rules of upstream's typer (`Typing.f` in `src/lib-wax/typing.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) that are not part of any lane: the
compiler rejects a module that breaks them instead of emitting an invalid one. Each rule
quotes the reference compiler's message.

* **Attributes:** only the names a field accepts (`Unknown annotation 'x'.`), and a guard
  only on `export` and `start`.
  A `data` or `elem` field accepts none (`SegmentAttrs`).
* **Compilation priorities:** `priority` within `u32`, not on an import; `optimization` or
  `run_once` only with a `priority`, and not both.
* **Exports and start:** export names unique, at most one start function, and that
  function, defined or imported, of type `[] → []` (its inline signature, else its
  referenced function type: `startArity`).
* **Module annotations:** at most one `#![module]`, which must be a string; every
  `#![feature]` a known feature.
* **Type and alias names:** one namespace, each name bound once, checked in upstream's
  order (`checkTypeNames`).
* **Types:** no type named after a built-in (`reserved_type_names`); `cont` over a
  function type only. A declaration with a supertype or a descriptor clause is reported
  as not implemented until the gc lane, which validates subtyping and descriptors, is
  wired: it is never emitted unchecked.
* **Memories:** page size 1 or 65536; maximum not below minimum; sizes within the
  address space; a shared memory has a maximum.
* **Constant expressions** (`constant_instruction`): global initializers.

Checks under a `#[if]` are not made here; conditional modules are reported by the module
driver.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Check

open Target Elab

/-- `reserved_type_names`. -/
def reservedTypeNames : List String :=
  ["i32", "i64", "f32", "f64", "v128", "i8", "i16",
   "i32_s", "i32_u", "i32_s_strict", "i32_u_strict", "i64_s", "i64_u", "i64_s_strict",
   "i64_u_strict", "f32_s", "f32_u", "f64_s", "f64_u",
   "any", "array", "eq", "exn", "extern", "func", "i31", "nocont", "noexn", "noextern",
   "nofunc", "none", "struct", "atomic"]

/-- The attributes each kind of field accepts. -/
def allowedAttrs : ModuleField Loc → List String
  | .func .. => ["export", "start", "priority", "optimization", "run_once"]
  | .global .. | .tag .. | .memory .. | .table .. => ["export"]
  | _ => []

def importAttrs : ImportKind → List String
  | .func .. => ["export", "import", "start"]
  | _ => ["export", "import"]

def checkAttrs (allowed : List String) (attrs : List Attribute) (isImport : Bool := false) :
    Except String Unit := do
  for a in attrs do
    if isImport && (a.name == "priority" || a.name == "optimization" || a.name == "run_once") then
      throw "The priority annotation is not allowed here."
    unless allowed.contains a.name do throw s!"Unknown annotation '{a.name}'."
    if a.guard.isSome && a.name != "export" && a.name != "start" then
      throw s!"A conditional guard is only allowed on an export or start annotation, not on {a.name}."

/-- An integer attribute value within `u32`. -/
def u32Value (what : String) : Option (Instr Loc) → Except String Unit
  | some (.mk (.int n) _ _) =>
    match intOfString? n with
    | some v => if v < 2 ^ 32 then .ok () else .error s!"The {what} annotation expects an integer in the u32 range."
    | none => .error s!"The {what} annotation expects an integer in the u32 range."
  | _ => .error s!"The {what} annotation expects an integer in the u32 range."

def checkPriority (attrs : List Attribute) : Except String Unit := do
  let has (n : String) := attrs.any (·.name == n)
  for a in attrs do
    if a.name == "priority" then u32Value "priority" a.value
    if a.name == "optimization" then u32Value "optimization" a.value
  if (has "optimization" || has "run_once") && !has "priority" then
    throw s!"The '#[{if has "optimization" then "optimization" else "run_once"}]' attribute needs a '#[priority = n]'."
  if has "optimization" && has "run_once" then
    throw "A function states at most one optimization priority"

/-- `memory` limits. -/
def checkMemory (a : AddrType) (l : Option Full.Limits) (page : Option Nat) (shared : Bool) :
    Except String Unit := do
  let p := page.getD 16
  unless p == 0 || p == 16 do throw "custom page size must be 1 or 65536"
  let bits := match a with | .i32 => 32 | .i64 => 64
  let limit := 2 ^ (bits - p)
  if let some (mi, ma) := l then
    if mi.toNat > limit then throw "memory size is too large"
    if let some ma := ma then
      if ma.toNat > limit then throw "memory size is too large"
      if ma < mi then throw "maximum size should be larger than the minimal size"
    else if shared then throw "A shared memory must have a maximum size"
  else if shared then throw "A shared memory must have a maximum size"

/-- Whether a value type mentions an exact reference (custom descriptors). -/
def valUsesExact : ValType → Bool
  | .ref ⟨_, .exact _⟩ => true
  | _ => false

def funcUsesExact (f : FuncType) : Bool :=
  f.params.any (valUsesExact ·.desc.2) || f.results.any valUsesExact

def importUsesExact (d : ImportDecl) : Bool := match d.kind with
  | .func _ sign exact => exact || (sign.map funcUsesExact).getD false
  | .global _ t => valUsesExact t
  | _ => false

/-- Whether a declaration's types use the custom-descriptors proposal: exact references
or descriptor clauses. Instructions are checked by the gc lane. -/
def usesCustomDescriptors (m : Module Loc) : Bool :=
  m.any fun f => match f.desc with
    | .type_ r => r.any fun x =>
        let st := x.desc.2
        st.descriptor.isSome || st.describes.isSome || match st.typ with
          | .func ft => funcUsesExact ft
          | .struct fs => fs.any fun fd => match fd.desc.2.typ with
            | .value v => valUsesExact v
            | _ => false
          | .array fd => match fd.typ with
            | .value v => valUsesExact v
            | _ => false
          | .cont _ => false
    | .func _ _ sign _ _ => (sign.map funcUsesExact).getD false
    | .global _ _ t _ _ => (t.map valUsesExact).getD false
    | .import_ _ d => importUsesExact d.desc
    | .importGroup _ ds => ds.any (importUsesExact ·.desc)
    | _ => false

/-- The custom-descriptors gate: a module that uses the proposal needs it enabled, and a
module that declares it must not have it disabled on the command line. -/
def checkFeatures (m : Module Loc) (declared : Bool) (cliOff : Bool) (enabled : Bool) :
    Except String Unit := do
  if declared && cliOff then
    throw "This module requires the custom-descriptors feature, which is disabled on the command line"
  if usesCustomDescriptors m && !enabled then
    throw "This uses the custom-descriptors feature, which is not enabled"

/-- `check_unique_param_names`: a parameter name used twice in one signature. -/
def checkUniqueParams (sign : FuncType) : Except String Unit := do
  let mut seen : List String := []
  for p in sign.params do
    if let some n := p.desc.1 then
      if seen.contains n.desc then
        throw s!"{n.loc.start}-{n.loc.stop}: Several parameters have the same name '{n.desc}'."
      seen := n.desc :: seen

/-- The signatures a module declares outside its type definitions: functions, imported
functions and tags (where upstream's function typing checks them). The function types of
type definitions are checked with their names, a `rec` group at a time
(`checkTypeNames`), so they are not repeated here. -/
def declaredSigs (m : Module Loc) : List FuncType :=
  m.flatMap fun f => match f.desc with
    | .func _ _ (some s) _ _ | .tag _ _ (some s) _ => [s]
    | .import_ _ d => imp d.desc
    | .importGroup _ ds => ds.flatMap (imp ·.desc)
    | _ => []
where
  imp (d : ImportDecl) : List FuncType := match d.kind with
    | .func _ (some s) _ | .tag _ (some s) => [s]
    | _ => []

/-- The parameter and result counts of a function as upstream's start check resolves its type
(`start_function_signature`, for defined and imported functions alike). Only the counts
matter, since the rule is `[] → []`:
* an inline signature gives them, whether or not a type reference is also written: it is
  what the function declares, and agrees with the reference whenever the module is valid (a
  disagreement is rejected either way, so the verdict is kept in every output mode, and the
  resolver's spelling-sensitive comparison is not repeated here);
* otherwise the referenced function type gives them;
* no signature at all is `fn()`.

`none` when there is a reference but no inline signature, and the reference is not a
declared function type (unbound, or another kind of type): that is reported by its own check,
in every output mode, which this one must not pre-empt. With an inline signature the lowering
does not look the reference up, so the inline arity is checked (rejecting a non-nullary one,
as this check always has), and the verdict holds in WAT too. -/
def startArity (types : List (String × SubType)) (typ : Option Ident) (sign : Option FuncType) :
    Option (Nat × Nat) :=
  let arity (s : FuncType) : Nat × Nat := (s.params.length, s.results.length)
  match typ with
  | none => some (arity (sign.getD ⟨[], []⟩))
  | some t =>
    match types.lookup t.desc with
    | some { typ := .func ft, .. } => some (arity (sign.getD ft))
    | _ => sign.map arity

/-- `start_function_signature`: a `#[start]` function, defined or imported, has no
parameters and no results. -/
def checkStart (types : List (String × SubType)) (typ : Option Ident) (sign : Option FuncType) :
    Except String Unit := do
  if let some (ps, rs) := startArity types typ sign then
    unless ps == 0 && rs == 0 do
      throw "The start function must have no parameters and no results"

/-- **Type and alias names** (`add_alias`, `add_type`): types and value-type aliases share
one namespace, and a name is bound at most once in it. Upstream registers them in two
phases, and this follows its order for the checks made here (names, and type definitions'
parameter names), so among these the first error is the one it reports:
1. **Aliases**, in source order: a reserved name, then a name some type of the module
   bears ("A type named 'w' is already bound.", at the alias), then an earlier alias
   ("A type alias named 'w' is already bound.", at the later one).
2. **Types**, one `rec` group at a time: each member's name (reserved, then an earlier
   type: "A type named 't' is already bound.", at the later one), then the members'
   function signatures (`check_unique_param_names`).

**Not modelled: errors inside an earlier type's definition.** Upstream resolves each group's
definitions before registering the next group, so an invalid definition (an unbound type
reference, say) in an earlier group is reported before a later group's repeated name.
Type references are resolved later in this pipeline, so here the repeated name is reported
first: the verdict is the same, the first message is not (`type t = fn(&nope); type t =
fn();`).

Only top-level fields are read: under conditionals this runs on each specialization
(`Pipeline.checkConfigurations`, and `-D`), so names in disjoint branches never meet.
Membership uses hash sets built in one pass, so the check is linear in the module. -/
def checkTypeNames (m : Module Loc) : Except String Unit := do
  let at_ (x : Ident) (msg : String) : String := s!"{x.loc.start}-{x.loc.stop}: {msg}"
  let groups : List (List (Located (Ident × SubType))) :=
    m.filterMap fun f => match f.desc with
      | .type_ r => some r
      | _ => none
  let typeNames : Std.HashSet String :=
    groups.foldl (fun acc r => r.foldl (fun acc x => acc.insert x.desc.1.desc) acc) {}
  let mut aliases : Std.HashSet String := {}
  for f in m do
    if let .typeAlias n _ := f.desc then
      if reservedTypeNames.contains n.desc then throw s!"'{n.desc}' is a reserved built-in type name."
      if typeNames.contains n.desc then throw (at_ n s!"A type named '{n.desc}' is already bound.")
      if aliases.contains n.desc then throw (at_ n s!"A type alias named '{n.desc}' is already bound.")
      aliases := aliases.insert n.desc
  let mut seen : Std.HashSet String := {}
  for r in groups do
    for x in r do
      let n := x.desc.1
      if reservedTypeNames.contains n.desc then throw s!"'{n.desc}' is a reserved built-in type name."
      if seen.contains n.desc then throw (at_ n s!"A type named '{n.desc}' is already bound.")
      seen := seen.insert n.desc
    for x in r do
      if let .func s := x.desc.2.typ then checkUniqueParams s

/-- The syntactic module checks (everything but constant expressions). -/
def checkModule (m : Module Loc) : Except String Unit := do
  checkTypeNames m
  for s in declaredSigs m do checkUniqueParams s
  let mut exportsSeen : List String := []
  let mut starts : List String := []
  let mut moduleNames := 0
  let types : List (String × SubType) :=
    m.flatMap fun f => match f.desc with
      | .type_ r => r.map fun x => (x.desc.1.desc, x.desc.2)
      | _ => []
  for f in m do
    let exportOf (name : String) (attrs : List Attribute) : Except String (List String) :=
      exports name attrs
    match f.desc with
    | .type_ r =>
      for x in r do
        if reservedTypeNames.contains x.desc.1.desc then
          throw s!"'{x.desc.1.desc}' is a reserved built-in type name."
        if let .cont k := x.desc.2.typ then
          match types.lookup k.desc with
          | some { typ := .func _, .. } => pure ()
          | _ => throw "Expected function type."
    | .typeAlias n _ =>
      if reservedTypeNames.contains n.desc then throw s!"'{n.desc}' is a reserved built-in type name."
    | .moduleAnnotation attrs =>
      for a in attrs do
        if a.name == "module" then
          moduleNames := moduleNames + 1
          if (stringValue? a.value).isNone then throw "The module annotation expects a string."
        if a.name == "feature" then
          match stringValue? a.value with
          | some (.ok n) =>
            if (Full.Feature.ofName n).isNone then throw s!"Unknown feature '{n}'."
          | _ => throw "The feature annotation expects a string."
    | .func n typ sign _ attrs =>
      checkAttrs (allowedAttrs f.desc) attrs
      checkPriority attrs
      exportsSeen := exportsSeen ++ (← exportOf n.desc attrs)
      if attrs.any (·.name == "start") then
        starts := starts ++ [n.desc]
        checkStart types typ sign
    | .global n _ _ _ attrs | .tag n _ _ attrs =>
      checkAttrs (allowedAttrs f.desc) attrs
      exportsSeen := exportsSeen ++ (← exportOf n.desc attrs)
    | .memory n a l p sh _ attrs =>
      checkAttrs (allowedAttrs f.desc) attrs
      checkMemory a l p sh
      exportsSeen := exportsSeen ++ (← exportOf n.desc attrs)
    | .table n _ _ _ _ attrs =>
      checkAttrs (allowedAttrs f.desc) attrs
      exportsSeen := exportsSeen ++ (← exportOf n.desc attrs)
    | .import_ _ d | .importGroup _ [d] =>
      checkAttrs (importAttrs d.desc.kind) d.desc.attributes (isImport := true)
      exportsSeen := exportsSeen ++ (← exportOf d.desc.id.desc d.desc.attributes)
      if let .memory a l p sh := d.desc.kind then checkMemory a l p sh
      if d.desc.attributes.any (·.name == "start") then
        starts := starts ++ [d.desc.id.desc]
        if let .func typ sign _ := d.desc.kind then checkStart types typ sign
    | .importGroup _ ds =>
      for d in ds do
        checkAttrs (importAttrs d.desc.kind) d.desc.attributes (isImport := true)
        exportsSeen := exportsSeen ++ (← exportOf d.desc.id.desc d.desc.attributes)
        if let .memory a l p sh := d.desc.kind then checkMemory a l p sh
        if d.desc.attributes.any (·.name == "start") then
          starts := starts ++ [d.desc.id.desc]
          if let .func typ sign _ := d.desc.kind then checkStart types typ sign
    | .data _ _ _ attrs | .elem _ _ _ _ attrs => SegmentAttrs.check attrs
    | _ => pure ()
  if moduleNames > 1 then throw "A module can have at most one name annotation."
  if starts.length > 1 then throw "A module can have at most one start function"
  let rec dup : List String → Option String
    | [] => none
    | x :: xs => if xs.contains x then some x else dup xs
  if let some x := dup exportsSeen then throw s!"There is already an export of name '{x}'"
  -- The type section's rules (supertypes, finality, descriptor pairing), checked by the
  -- gc lane on the declared recursion groups.
  let groups := m.filterMap fun f => match f.desc with | .type_ r => some r | _ => none
  if let some (_, msg) := GC.TypeTable.checkDefs (GC.TypeTable.ofRecTypes groups) then throw msg

namespace Constant

/-- The rejection of a non-constant node. -/
def required : Except String Unit := .error "Only constant expressions are allowed here."

/-- The rejection of a read of a mutable global. -/
def mutableRead : Except String Unit :=
  .error "A constant expression may only read an immutable global."

mutual

/-- `constant_instruction` on one node (structural on the instruction). -/
def go (t : Typing) (globals : List (String × Bool)) : TypedInstr → Except String Unit
  | .mk d info h => goDesc t globals d info h

/-- One node, given its description, annotation and hints. `t.valType?` reads the node
`.mk d info h` itself. -/
def goDesc (t : Typing) (globals : List (String × Bool)) :
    InstrDesc Annot → Annot → Hints → Except String Unit
  | d, info, h =>
    match d with
    | .get x =>
      match globals.lookup x.desc with
      | some true => mutableRead
      | _ => pure ()
    | .null | .structDefault _ | .int _ | .float _ | .char _ | .string .. => pure ()
    | .arrayDefault _ len => go t globals len
    | .struct _ fs => goFields t globals fs
    | .arrayFixed _ es => goList t globals es
    | .array _ a b => do go t globals a; go t globals b
    | .contNew _ f => go t globals f
    | .binOp op a b =>
      match op.desc with
      | .add | .sub | .mul => do
        go t globals a; go t globals b
        match t.valType? (.mk d info h) with
        | some .i32 | some .i64 => pure ()
        | _ => required
      | _ => required
    | .cast v (.valtype (.ref _)) => go t globals v
    | .unOp op v =>
      match op.desc, v.desc with
      | .pos, _ => go t globals v
      | .neg, .int _ | .neg, .float _ => pure ()
      | _, _ => required
    | .call ⟨.path ns _, _, _⟩ _ => if ns.desc == "v128" then pure () else required
    -- A function used as a value (`ref.func`), as the calls lane records it.
    | .path ns _ => if ns.desc == "<func>" then pure () else required
    | _ => required

/-- A struct's fields in order, stopping at the first error: a field with a value checks the
value, a field without one (a shorthand) reads the name as a global. -/
def goFields (t : Typing) (globals : List (String × Bool)) :
    List (Ident × Option TypedInstr) → Except String Unit
  | [] => pure ()
  | (_, some v) :: fs => do go t globals v; goFields t globals fs
  | (n, none) :: fs => do
    match globals.lookup n.desc with
    | some true => mutableRead
    | _ => pure ()
    goFields t globals fs

/-- A list of nodes in order, stopping at the first error. -/
def goList (t : Typing) (globals : List (String × Bool)) : List TypedInstr → Except String Unit
  | [] => pure ()
  | e :: es => do go t globals e; goList t globals es

end

end Constant

/-- `constant_instruction`: whether an initializer is a constant expression. `globals`
gives each global's mutability; a name that is not a global is a function (`ref.func`).
The recursion is structural (`Constant.go`); struct fields and fixed-array elements are checked
left to right, stopping at the first error. -/
def constant (t : Typing) (globals : List (String × Bool)) (i : TypedInstr) :
    Except String Unit :=
  Constant.go t globals i

end Silmaril.Wasm.Wax.Full.Lower.Check
