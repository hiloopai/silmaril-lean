module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.TextModule.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Join.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.DeclareRefs.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Sugar.Defs

@[expose] public section

/-! # Wax full lowering: resolving a text module to the target output

`module_` of `src/lib-wasm/text_to_binary.ml` and `src/lib-wasm/declare_refs.ml` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). It takes the published text-instance
module (`Target.Text.Module`) to the published target shape (`Target.Output`). The three
parts of the output are filled as follows.

* **Payload.** Function bodies are hint-free; the hints move to the metadata. Names inside
  the types are erased. Implicit function types are appended after the explicit types as
  singleton final groups, in upstream's order: imports, function declarations, function
  bodies, table initializers, globals, element segments, data segments, then tags. An
  explicit `(type x)` use stays `x`.
* **Metadata.** It records:
  - the hints, keyed by instruction ordinal (`Target.detachHints`);
  - each function's compilation priority;
  - the `name` maps: module, functions, locals including parameters, labels in pre-order,
    types, fields, tags, globals, tables, memories, data and element segments;
  - one `+name` `target_features` entry per distinct `(@feature …)`.
* **Encoding.** A compact import group becomes an `ImportGroup` when `compactImports` is
  set. Otherwise every import is written alone; upstream gates the grouping on the
  compact-import-section feature in the same way.

The Wax notations `(@string …)`/`(@char …)` are checked and expanded over the whole
module first (`SugarExpand.expandChecked`), before declaration discovery, as plain WAT
does. The resolver itself never meets them.

Upstream's `Declare_refs` pass runs next when `declareRefs` is set, as `wax` does for
WAT input. It declares every function that a body references with `ref.func` and that no
initializer or export already declares. It extends the first declarative `func` segment,
or appends one.

Not handled, and reported as errors: `(@if …)` around fields, which upstream also
rejects for binary output, and `(@string …)` globals, which need upstream's string-type
interning.
-/

namespace Silmaril.Wasm.Wax.Full.Resolve

open Target Target.Text

structure Options where
  /-- Write compact import groups (`-X compact-import-section`). -/
  compactImports : Bool := false
  /-- Run upstream's `Declare_refs` first. -/
  declareRefs : Bool := true
  deriving Inhabited

/-! ## Pass 1: index spaces -/

/-- The kind of an import description. -/
def textKind : Target.Text.ImportDesc → ExternKind
  | .func .. => .func | .memory _ => .memory | .table _ => .table
  | .global _ => .global | .tag _ => .tag

/-- Pass 1 (`module_`'s first fold): every index space, in field order. -/
def spaces (fields : List Target.Text.ModuleField) : Except String Env := do
  let mut env : Env := {}
  for f in fields do
    for (id, d, _) in fieldImports f do
      match textKind d with
      | .func => env := { env with funcs := env.funcs.push id }
      | .table => env := { env with tables := env.tables.push id }
      | .memory => env := { env with memories := env.memories.push id }
      | .global => env := { env with globals := env.globals.push id }
      | .tag => env := { env with tags := env.tags.push id }
    match f with
    | .types r =>
      let base := env.types.size
      env := { env with
        types := env.types ++ r.map (·.1)
        fields := env.fields ++ (r.toList.zipIdx.filterMap fun ((_, s), k) =>
          match s.typ with
          | .struct fs =>
            if fs.any (·.1.isSome) then some (base + k, fs.map (·.1)) else none
          | _ => none) }
    | .func id .. => env := { env with funcs := env.funcs.push id }
    | .table id .. => env := { env with tables := env.tables.push id }
    | .memory id .. => env := { env with memories := env.memories.push id }
    | .global id .. => env := { env with globals := env.globals.push id }
    | .tag id .. => env := { env with tags := env.tags.push id }
    | .elem id .. => env := { env with elems := env.elems.push id }
    | .data id .. => env := { env with datas := env.datas.push id }
    | .stringGlobal .. => throw "(@string …) globals are not supported by this resolver"
    | .moduleIf .. => throw "conditional annotations cannot be emitted to the binary format"
    | .typeAlias id t => env := { env with aliases := env.aliases ++ [(id, t)] }
    | _ => pure ()
  return env

/-- The explicit types, resolved, with their indices; and upstream's reusable ones
(alone in their group, final, without a supertype). -/
def explicitTypes (env : Env) (fields : List Target.Text.ModuleField) :
    Except String (List BRecType × List (Nat × BFuncType) × List (Nat × BFuncType)) := do
  let mut groups := []
  let mut funcs := []
  let mut eligible := []
  let mut base := 0
  for f in fields do
    if let .types r := f then
      let g ← r.mapM fun (_, s) => do pure ((none : Option String), ← subType env s)
      for ((_, s), k) in g.toList.zipIdx do
        if let .func ft := s.typ then
          funcs := funcs ++ [(base + k, ft)]
          if g.size == 1 && s.final && s.supertype.isNone then
            eligible := eligible ++ [(base + k, ft)]
      groups := groups ++ [g]
      base := base + r.size
  return (groups, funcs, eligible)
where
  subType (env : Env) (s : Target.SubType TIdx String) : Except String BSubType := do
    let typ ← match s.typ with
      | .func ft => .func <$> funcType env ft
      | .struct fs => .struct <$> fs.mapM fun (_, ft) => do
          pure ((none : Option String), ← fieldType env ft)
      | .array ft => .array <$> fieldType env ft
      | .cont i => .cont <$> env.types.resolve "type" i
    let sup ← s.supertype.mapM (env.types.resolve "type")
    let desc ← s.descriptor.mapM (env.types.resolve "type")
    let descr ← s.describes.mapM (env.types.resolve "type")
    pure { typ, supertype := sup, final := s.final, descriptor := desc, describes := descr }
  fieldType (env : Env) (f : Target.FieldType TIdx String) : Except String BFieldType := do
    let t ← match f.typ with
      | .value v => .value <$> valType env v
      | .packed p => pure (.packed p)
    pure ⟨f.mutable, t⟩

/-! ## Pass 2 helpers -/

abbrev MM := StateT TypeUses (Except String)

def lift {α : Type} (e : Except String α) : MM α := StateT.lift e

/-- A constant expression (no labels, no locals); hints have nowhere to go and are
dropped, as upstream's binary has no place for them. -/
def constExpr (env : Env) (e : List TInstr) : MM (List BInstr) := do
  pure (eraseHints (← instrs env [] e))

def importDesc (env : Env) : Target.Text.ImportDesc → MM Target.ImportDesc
  | .func exact tu => do pure (.func exact (← typeUse env tu))
  | .memory l => pure (.memory l)
  | .table t => do pure (.table ⟨t.limits, ← lift (refType env t.reftype)⟩)
  | .global g => do pure (.global ⟨g.mutable, ← lift (valType env g.typ)⟩)
  | .tag tu => do pure (.tag (← typeUse env tu))

/-- The number of parameters of a function type index (explicit or implicit). -/
def paramCount (funcs : List (Nat × BFuncType)) (st : TypeUses) (i : Nat) : Option Nat :=
  match funcs.find? (·.1 == i) with
  | some (_, f) => some f.params.size
  | none => (st.known.find? (·.2 == i)).map (·.1.params.size)

/-- Packed data (8 or 16 bits) admits signed Int32 hex spellings (`isNarrow`).
For `2^32 - 2^(w-1) ≤ n < 2^32`, `n` denotes `n - 2^32` and fits signed
width `w`. Everything else must pass the ordinary width-specific reader. -/
def packedDataBits (w : Nat) (lit : String) : Except String Nat :=
  if lit.startsWith "0x" then
    match intBits 32 lit with
    | .ok n =>
      if 2 ^ 32 - 2 ^ (w - 1) ≤ n then .ok (n % 2 ^ w) else intBits w lit
    | .error _ => intBits w lit
  else intBits w lit

/-- The little-endian encoding of a typed numeric data run (`Misc.encode_scalar`). -/
def dataScalar (t : Target.StorageType TIdx String) (lit : String) : Except String (List UInt8) :=
  match t with
  | .packed .i8 => do pure (le 1 (← packedDataBits 8 lit))
  | .packed .i16 => do pure (le 2 (← packedDataBits 16 lit))
  | .value .i32 => do pure (le 4 (← intBits 32 lit))
  | .value .i64 => do pure (le 8 (← intBits 64 lit))
  | .value .f32 => do pure (le 4 (← floatBits .f32 lit))
  | .value .f64 => do pure (le 8 (← floatBits .f64 lit))
  | _ => throw "data runs hold numbers"

def dataBytes (d : Target.Text.DataVal) : Except String ByteArray := do
  let parts ← d.mapM fun
    | .str b => pure b.toList
    | .numList t vs => do pure (← vs.mapM (dataScalar t)).flatten
    | .v128List vs => do pure (← vs.mapM fun v => do pure (← v128WithPacked packedDataBits v).toList).flatten
  pure ⟨parts.flatten.toArray⟩

/-- `collect_labels`: the label names of a body, numbered in pre-order. -/
def labelNames (is : List TInstr) : List (Nat × String) :=
  ((preorderList is).filterMap fun
    | .block l .. | .loop l .. | .if l .. | .tryTable l .. | .try l .. => some l
    | _ => none).zipIdx.filterMap fun (l, k) => l.map (k, ·)

/-- `invert_map` of a space: the named indices. -/
def named (sp : Space) : List (Nat × String) :=
  sp.toList.zipIdx.filterMap fun (n, i) => n.map (i, ·)

def count (cs : List (ExternKind × Nat)) (k : ExternKind) : Nat :=
  ((cs.find? (·.1 == k)).map (·.2)).getD 0

def bump (cs : List (ExternKind × Nat)) (k : ExternKind) : List (ExternKind × Nat) :=
  (k, count cs k + 1) :: cs.filter (·.1 != k)

def zeroConst (a : AddressType) : BInstr :=
  match a with
  | .i32 => .const (.i32 0)
  | .i64 => .const (.i64 0)

/-! ## The module -/

/-- The type uses of the defined functions, in order. -/
def funcDecls (fields : List Target.Text.ModuleField) : List TTypeUse :=
  fields.filterMap fun | .func _ tu .. => some tu | _ => none

/-- The function section: each declaration's type use, resolved in order. -/
def resolveDecls (env : Env) (tus : List TTypeUse) : MM (List Nat) := tus.mapM (typeUse env)

/-- The module after `Declare_refs` (when enabled). -/
def prepared (opts : Options) (m : Target.Text.Module) : Target.Text.Module :=
  if opts.declareRefs then declareRefs m else m

/-- `Text_to_binary.module_`: a text module to the target output. -/
def module_ (opts : Options := {}) (m0 : Target.Text.Module) : Except String Output := do
  let m := prepared opts (← SugarExpand.expandChecked m0)
  let fields := m.fields
  let env ← spaces fields
  let (explicit, funcTys, eligible) ← explicitTypes env fields
  let env := { env with funcTypes := funcTys }
  let st0 := TypeUses.ofTypes env.types.size eligible
  let imports := fields.flatMap fun f => match f with
    | .import_ mod nm _ d _ => [(mod, nm, d)]
    | .importGroup1 mod items => items.map fun (nm, _, d) => (mod, nm, d)
    | .importGroup2 mod d items => items.map fun nm => (mod, nm, d)
    | _ => []
  let numFuncImports := (imports.filter fun (_, _, d) => textKind d == .func).length
  -- Imports, then function declarations; then everything else.
  let (imps, st1) ← (imports.mapM fun (mod, nm, d) => do
      pure ({ «module» := mod, name := nm, desc := ← importDesc env d } : Target.Import)).run st0
  let (functions, st2) ← (resolveDecls env (funcDecls fields)).run st1
  let rest : MM Output := do
    -- Bodies.
    let defs := fields.filterMap fun
      | .func _ tu locals body _ prio => some (tu, locals, body, prio) | _ => none
    let mut code := []
    let mut codeMd := []
    let mut localNames := []
    let mut labels := []
    for (d, k) in defs.zipIdx do
      let (tu, locals, body, prio) : TTypeUse × List (Option String × TValType) × List TInstr ×
        Option Priority := d
      let ti := functions[k]!
      let st ← get
      let unnamed := match tu with
        | (some _, none) => (paramCount funcTys st ti).getD 0
        | _ => 0
      let paramIds := match tu with
        | (_, some f) => f.params.toList.map fun (p : Option String × TValType) => p.1
        | _ => []
      let lsp : Space := (List.replicate unnamed none ++ paramIds ++
        locals.map fun (p : Option String × TValType) => p.1).toArray
      let fenv := { env with locals := lsp }
      let ls ← lift (locals.mapM fun (_, t) => valType env t)
      let b ← instrs fenv [] body
      let (b', hs) := detachHints b
      code := code ++ [({ locals := ls, body := b' } : Code)]
      unless hs.isEmpty && prio.isNone do
        codeMd := codeMd ++ [(k, ({ hints := hs, priority := prio } : CodeMetadata))]
      let fi := numFuncImports + k
      unless (named lsp).isEmpty do localNames := localNames ++ [(fi, named lsp)]
      unless (labelNames body).isEmpty do labels := labels ++ [(fi, labelNames body)]
    -- Tables, memories, globals.
    let tables ← (fields.filterMap fun | .table _ t i _ => some (t, i) | _ => none).mapM
      fun (t, i) => do
        let ty : Target.TableType Nat := ⟨t.limits, ← lift (refType env t.reftype)⟩
        match i with
        | .expr e => pure ({ type := ty, init := some (← constExpr env e) } : Target.Table)
        | _ => pure ({ type := ty } : Target.Table)
    let memories := fields.filterMap fun | .memory _ l _ _ => some l | _ => none
    let globals ← (fields.filterMap fun | .global _ g i _ => some (g, i) | _ => none).mapM
      fun (g, i) => do
        pure ({ type := ⟨g.mutable, ← lift (valType env g.typ)⟩, init := ← constExpr env i }
          : Target.Global)
    -- Exports, in field order (inline exports with their entity).
    let mut exports := []
    let mut counts : List (ExternKind × Nat) := []
    for f in fields do
      let entity : Option (ExternKind × List String) := match f with
        | .func _ _ _ _ ex _ => some (.func, ex)
        | .table _ _ _ ex => some (.table, ex)
        | .memory _ _ _ ex => some (.memory, ex)
        | .global _ _ _ ex => some (.global, ex)
        | .tag _ _ ex => some (.tag, ex)
        | _ => none
      for (_, d, ex) in fieldImports f do
        for e in ex do
          exports := exports ++ [{ name := e, kind := textKind d, index := count counts (textKind d) }]
        counts := bump counts (textKind d)
      if let some (k, ex) := entity then
        for e in ex do exports := exports ++ [{ name := e, kind := k, index := count counts k }]
        counts := bump counts k
      if let .export nm k i := f then
        let sp := match k with
          | .func => env.funcs | .table => env.tables | .memory => env.memories
          | .global => env.globals | .tag => env.tags
        exports := exports ++ [{ name := nm, kind := k, index := ← lift (sp.resolve "export target" i) }]
    let start ← match fields.findSome? (fun | .start f => some f | _ => none) with
      | some f => some <$> lift (env.funcs.resolve "function" f)
      | none => pure none
    -- Element segments (with tables' inline segments), in field order.
    let mut elem := []
    let mut tableIdx := (imports.filter fun (_, _, d) => textKind d == .table).length
    for f in fields do
      match f with
      | .elem _ t init mode =>
        let mode ← match mode with
          | .passive => pure SegmentMode.passive
          | .declare => pure .declare
          | .active i off => do
            pure (.active (← lift (env.tables.resolve "table" i)) (← constExpr env off))
        let ty ← lift (refType env t)
        let items ← init.mapM (constExpr env)
        elem := elem ++ [({ type := ty, init := items, mode := mode } : Elem)]
      | .table _ t (.segment es) _ =>
        let ty ← lift (refType env t.reftype)
        let items ← es.mapM (constExpr env)
        let md : SegmentMode := .active tableIdx [zeroConst t.limits.addressType]
        elem := elem ++ [({ type := ty, init := items, mode := md } : Elem)]
        tableIdx := tableIdx + 1
      | .table .. => tableIdx := tableIdx + 1
      | _ => pure ()
    -- Data segments (with memories' inline data), in field order.
    let mut data := []
    let mut memIdx := (imports.filter fun (_, _, d) => textKind d == .memory).length
    for f in fields do
      match f with
      | .data _ init mode =>
        let mode ← match mode with
          | .passive => pure SegmentMode.passive
          | .active i off => do
            pure (.active (← lift (env.memories.resolve "memory" i)) (← constExpr env off))
        data := data ++ [({ init := ← lift (dataBytes init), mode } : Data)]
      | .memory _ l (some init) _ =>
        let bs ← lift (dataBytes init)
        let md : SegmentMode := .active memIdx [zeroConst l.addressType]
        data := data ++ [({ init := bs, mode := md } : Data)]
        memIdx := memIdx + 1
      | .memory .. => memIdx := memIdx + 1
      | _ => pure ()
    -- Tags last.
    let tags ← (fields.filterMap fun | .tag _ tu _ => some tu | _ => none).mapM (typeUse env)
    let st ← get
    let implicit : List BRecType := st.added.toList.map fun f =>
      #[(none, { typ := .func f, supertype := none, final := true })]
    let features := fields.foldl (fun acc f => match f with
      | .featureAnnotation n =>
        if acc.contains ('+'.toNat.toUInt8, n) then acc else acc ++ [('+'.toNat.toUInt8, n)]
      | _ => acc) []
    -- A `(@feature "compact-import-section")` field enables the encoding too, as the
    -- reference applies a module's declared features (`apply_declared_features`).
    -- `opts.compactImports` only enables: `false` is not an explicit disable, whose
    -- conflict with a declaration is rejected in lowering (`Lower.DeclaredFeatures`).
    let compact := opts.compactImports ||
      fields.any (· matches .featureAnnotation "compact-import-section")
    let groups := if compact then fields.filterMap fun
        | .import_ .. => some ImportGroup.single
        | .importGroup1 _ items => some (.byModule items.length)
        | .importGroup2 _ _ items => some (.byModuleAndDesc items.length)
        | _ => none
      else []
    let payload : Target.Module :=
      { types := (explicit ++ implicit).map RecType.eraseNames, imports := imps, functions,
        tables, memories, tags, globals, exports, start, elem, code, data }
    let names : Names :=
      { «module» := m.name, functions := named env.funcs, locals := localNames, labels,
        types := named env.types, fields := env.fields.map fun (i, sp) => (i, named sp),
        tags := named env.tags, globals := named env.globals, tables := named env.tables,
        memories := named env.memories, data := named env.datas, elem := named env.elems }
    pure { payload, metadata := { names, targetFeatures := features, code := codeMd },
           encoding := { importGroups := groups } }
  let (o, _) ← rest.run st2
  -- The function section is exactly the resolved declarations (`module_functions`).
  pure { o with payload := { o.payload with functions } }

end Silmaril.Wasm.Wax.Full.Resolve
