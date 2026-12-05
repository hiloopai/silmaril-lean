module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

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
* memories without data, and tags;
* module annotations (`#![module = …]`, `#![feature = …]`).

Each field also brings its sibling fields: inline exports, guarded exports and
`#[start]`. Field order follows upstream: features first, imports moved to the front
when a definition precedes one (`reorder_imports`, without conditionals).

Data and element segments, tables with initializers, memory data, conditional fields
(`#[if]`), and the declarative element segment that `ref.func` needs are not handled
yet. They are reported, never dropped.

The environment is built in source order:
* functions and imports are visible everywhere;
* a global is visible to the globals after it and to every function body.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target Elab

/-- Module options: `-X compact-import-section`. -/
structure ModuleOptions where
  compactImports : Bool := false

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
    | .tag n typ sign _ =>
      env := { env with tags := env.tags ++ [(n.desc, ← funcSigOf types typ sign)] }
    | .memory n a _ p sh data _ =>
      env := { env with memories := env.memories ++ [(n.desc, a, p, sh)],
                        datas := env.datas ++ data.filterMap (·.name.map (·.desc)) }
    | .table n a rt _ _ _ => env := { env with tables := env.tables ++ [(n.desc, a, rt)] }
    | .elem n rt _ _ _ => env := { env with elems := env.elems ++ [(n.desc, rt)] }
    | .data (some n) _ _ _ => env := { env with datas := env.datas ++ [n.desc] }
    | _ => pure ()
  return (types, { env with types })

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

/-- `reorder_imports` for a module without conditionals: imports move to the front,
stably, only when some definition precedes an import. -/
def reorderImports (fs : List Text.ModuleField) : List Text.ModuleField :=
  let needs := (fs.foldl (fun (seenDef, need) f =>
    (seenDef || isDefiningField f, need || (seenDef && isImportField f))) (false, false)).2
  if needs then fs.filter isImportField ++ fs.filter (!isImportField ·) else fs

/-- `module_`: elaborate and lower a whole module. -/
def lowerModule (m : Module Loc) (opts : ModuleOptions := {}) : Except String Text.Module := do
  let (types, env0) ← collectEnv m
  let remap : String → String := id
  let mut env := env0
  let mut out : List Text.ModuleField := []
  let mut name : Option String := none
  for f in m do
    match f.desc with
    | .type_ r =>
      let rt ← recType remap r
      out := out ++ [.types rt]
    | .typeAlias n t => out := out ++ [.typeAlias n.desc (valType remap t)]
    | .func n typ sign (label, body) attrs =>
      let s ← funcSigOf types typ sign
      let params := s.params.map (·.desc)
      let (typed, store) ← liftDiag (Elab.run env (elabFunc params s.results body f.loc label))
      let field ← lowerFunc ⟨store, {}⟩ n typ sign typed attrs label
      let guarded ← guardedExportFields .func n.desc attrs
      out := out ++ [field] ++ startFields n.desc attrs ++ guarded
    | .global n mutable typ init attrs =>
      let ((ty, code), _) ← liftDiag <| Elab.run env do
        let i' ← elabWith Elab.config init
        let c ← one i'
        let ity ← match typ with
          | some t => do let it ← resolveValType f.loc t; checkWith (mkHooks Elab.config) f.loc c it; pure it
          | none => resolveOmitted f.loc c
        let store := (← get).store
        match ((lowerWith Lower.lanes i').run ⟨store, {}⟩).run {} with
        | .ok (code, _) => pure ((typ.getD ity.toValType), code)
        | .error e => fail f.loc e
      env := { env with globals := env.globals ++ [(n.desc, mutable, ty)] }
      let guarded ← guardedExportFields .global n.desc attrs
      out := out ++ [.global (some n.desc) (globalType remap mutable ty) code (← exports n.desc attrs)] ++ guarded
    | .tag n typ sign attrs =>
      let guarded ← guardedExportFields .tag n.desc attrs
      out := out ++ [.tag (some n.desc) (typ.map (index remap), sign.map (funcType remap))
        (← exports n.desc attrs)] ++ guarded
    | .memory n a l p sh data attrs =>
      unless data.isEmpty do throw "memory data segments are not lowered yet (module lane)"
      out := out ++ [.memory (some n.desc) (limitsOf a l p sh) none (← exports n.desc attrs)]
    | .import_ md d =>
      let (desc, kind) := importDesc remap d.desc
      let imp : Text.ModuleField :=
        .import_ md.desc (← importName d.desc) (some d.desc.id.desc) desc (← exports d.desc.id.desc d.desc.attributes)
      out := out ++ [imp] ++ startFields d.desc.id.desc d.desc.attributes ++
        (← guardedExportFields kind d.desc.id.desc d.desc.attributes)
    | .importGroup md ds =>
      if opts.compactImports && ds.length ≥ 2 then
        let items ← ds.mapM fun d => do
          return ((← importName d.desc), some d.desc.id.desc, (importDesc remap d.desc).1)
        let siblings ← ds.flatMapM fun d => do
          let k := (importDesc remap d.desc).2
          return (← inlineExportFields k d.desc.id.desc d.desc.attributes) ++
            startFields d.desc.id.desc d.desc.attributes ++
            (← guardedExportFields k d.desc.id.desc d.desc.attributes)
        out := out ++ [.importGroup1 md.desc items] ++ siblings
      else
        let mut imps := []
        let mut sibs := []
        for d in ds do
          let (desc, kind) := importDesc remap d.desc
          imps := imps ++ [Text.ModuleField.import_ md.desc (← importName d.desc) (some d.desc.id.desc)
            desc (← exports d.desc.id.desc d.desc.attributes)]
          sibs := sibs ++ startFields d.desc.id.desc d.desc.attributes ++
            (← guardedExportFields kind d.desc.id.desc d.desc.attributes)
        out := out ++ imps ++ sibs
    | .moduleAnnotation attrs =>
      if name.isNone then name ← moduleName attrs
    | .data .. | .elem .. => throw "data and element segments are not lowered yet (module lane)"
    | .table .. => throw "tables are not lowered yet (module lane)"
    | .conditional .. => throw "conditional fields are not lowered yet (module lane)"
  return { name, fields := (← featureAnnotations m) ++ reorderImports out }

end Silmaril.Wasm.Wax.Full.Lower
