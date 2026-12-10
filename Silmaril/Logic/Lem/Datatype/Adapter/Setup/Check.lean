module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Scope
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Prepare

/-! # Allocate carriers in dependency order using the linker's module scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

theorem retained (P : Prepared) (s : Scope) (ds : List Surface.TypeDef)
    (b : Source.Batch s.path (environment P.ledger s.visible ds) ds)
    (g : Family) (mem : g ∈ P.families) :
    g.schema.group.Realizes (b.checked.install P.types) ∧
    g.schema.protectedHeads ⊆ (remember b P.ledger).heads :=
  Proofs.retained P s ds b g mem

def Prepared.advance (P : Prepared) (s : Scope) (k : Key) (ds : List Surface.TypeDef)
    (b : Source.Batch s.path (environment P.ledger s.visible ds) ds) : Prepared where
  types := b.checked.install P.types
  builtins := P.builtins
  ledger := remember b P.ledger
  families := ⟨k, P.ledger, schema b⟩ :: P.families
  realizes := List.forall_mem_cons.mpr
    ⟨b.checked.realizes _, fun g hg => (retained P s ds b g hg).1⟩
  covers := List.forall_mem_cons.mpr
    ⟨fun _ hc => hc, fun g hg => (retained P s ds b g hg).2⟩

/-- This pass allocates carriers only. Every original declaration,
including declarations skipped here, goes to the actual file linker. -/
def prepareScope (target : Surface.Target) : Nat → Prepared → Scope → List Surface.Decl →
    Check (Prepared × Scope)
  | _, P, s, [] => .ok (P, s)
  | 0, _, _, d :: _ => reject d.span "datatype preparation depth exhausted"
  | n+1, P, s, d :: rest => do
    match d.val with
    | .moduleDef x body =>
      let (P', child) ← prepareScope target n P (s.enter x.val) body
      prepareScope target n P' (s.leave x.val child) rest
    | .modules .. | .moduleAlias .. =>
      (action n target s d.span d.val).bind fun next =>
        prepareScope target n P next.val.1 rest
    | .types ds =>
      let some first := ds.head? | reject d.span "empty type declaration"
      (Source.elaborate s.path (environment P.ledger s.visible ds) ds).bind fun b => do
        let p := publication b
        unless availableTypes s ds && p.valid s do reject d.span "conflicting datatype publication"
        prepareScope target n (P.advance s (s.key first.name.val) ds b) (s.install p d.val) rest
    | _ => prepareScope target n P s rest

def prepareFiles (target : Surface.Target) (builtins : List TypeCtor) :
    Nat → Prepared → Registry → List Surface.File → Check Prepared
  | _, P, _, [] => .ok P
  | 0, _, _, f :: _ => reject (origin f) "datatype file budget exhausted"
  | n+1, P, reg, f :: fs => do
    let some p := pick reg (f :: fs) | reject (origin f) "cyclic datatype dependencies"
    let some name := moduleName p.file | reject (origin p.file) "invalid module name"
    let w := World.start {target, builtins} P.types
    let start := fileScope reg w p.file name
    let (P', s) ← prepareScope target (4 * p.file.source.utf8ByteSize + 1) P start p.file.decls
    prepareFiles target builtins n P' ((name, ⟨s.exports, accessible reg s.requests⟩) :: reg) p.rest

def initialEnv (builtins : List TypeCtor) (external : Source.Env) : Check Source.Env := do
  unless validBuiltins builtins do reject default "invalid datatype built-ins"
  let mut E := external
  for c in builtins do
    if (E.visible.lookup [c.name]).isNone then
      if c.numArity != 0 then reject default s!"missing numeric profile for {c.name}"
      let names := (List.range c.arity).map toString
      E := E.external [] c.name ⟨List.replicate c.arity .ty, names, []⟩
  return E

/-- Supply the same unqualified built-ins as the combined policy. For
external numeric heads the client supplies the mixed argument order. -/
def prepare (target : Surface.Target) (I : TypeModel) (files : List Surface.File)
    (builtins : List TypeCtor := scalarTypes) (external : Source.Env := .initial) :
    Check Prepared :=
  (validateInputs files).bind fun _ => (initialEnv builtins external).bind fun E =>
    prepareFiles target builtins files.length (.empty I E builtins) [] files

end Silmaril.Logic.Lem.Datatype.Adapter
