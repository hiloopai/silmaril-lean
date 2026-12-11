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
  indexed := P.indexed
  realizesIndexed := (P.rebase _ (fun c hc =>
    b.checked.agrees P.types c (Source.Groups.heads b.declared hc))).realizesIndexed
  coversIndexed g hg _ hc := List.mem_append_right _ (Source.Groups.heads b.declared (P.coversIndexed g hg hc))
  ledger := remember b P.ledger
  families := ⟨k, P.ledger, schema b⟩ :: P.families
  realizes := List.forall_mem_cons.mpr
    ⟨b.checked.realizes _, fun g hg => (retained P s ds b g hg).1⟩
  covers := List.forall_mem_cons.mpr
    ⟨fun _ hc => hc, fun g hg => (retained P s ds b g hg).2⟩

theorem Prepared.advance_agrees (P : Prepared) (s : Scope) (k : Key) (ds : List Surface.TypeDef)
    (b : Source.Batch s.path (environment P.ledger s.visible ds) ds) :
    Agrees P.ledger.heads (P.advance s k ds b).types P.types :=
  fun c hc => b.checked.agrees P.types c (Source.Groups.heads b.declared hc)

/-- Initial library interpretations are retained at each allocation. -/
structure Protected (I : TypeModel) (heads : List TypeCtor) where
  plan : Prepared
  within : heads ⊆ plan.ledger.heads
  agrees : Agrees heads plan.types I

variable {I : TypeModel} {heads : List TypeCtor}

def Protected.advance (Q : Protected I heads) (s : Scope) (k : Key) (ds : List Surface.TypeDef)
    (b : Source.Batch s.path (environment Q.plan.ledger s.visible ds) ds) : Protected I heads where
  plan := Q.plan.advance s k ds b
  within _ hc := List.mem_append_right _ (Source.Groups.heads b.declared (Q.within hc))
  agrees c hc := (Q.plan.advance_agrees s k ds b c (Q.within hc)).trans (Q.agrees c hc)

def Protected.advanceIndexed (Q : Protected I heads) (s : Scope) (k : Key) (ds : List Surface.TypeDef)
    (batch : {b : Indexed.Batch s.path (environment Q.plan.ledger s.visible ds) ds //
      ∀ D, Q.plan.prior.Realizes D → b.labels.Ready D}) : Protected I heads :=
  let b := batch.val
  let P := Q.plan
  let D := b.labels.install P.types b.checked
  have agree : Agrees P.ledger.heads D P.types :=
    fun c hc => b.labels.agrees _ _ c (Source.Groups.heads b.declared hc)
  have sub : P.ledger.heads ⊆ (rememberIndexed b P.ledger).heads :=
    fun _ hc => List.mem_append_right _ (Source.Groups.heads b.declared hc)
  let R := P.rebase D agree
  let plan : Prepared := { R with
    ledger := rememberIndexed b P.ledger
    covers := fun g hg _ hc => sub (R.covers g hg hc)
    indexed := ⟨k, P.ledger, b.schema, P.prior⟩ :: P.indexed
    realizesIndexed := List.forall_mem_cons.mpr ⟨b.labels.realizes _ _ (batch.property _ P.realizesPrior), R.realizesIndexed⟩
    coversIndexed := List.forall_mem_cons.mpr ⟨fun _ hc => hc, fun g hg _ hc => sub (P.coversIndexed g hg hc)⟩ }
  ⟨plan, fun _ hc => sub (Q.within hc), fun c hc => (agree c (Q.within hc)).trans (Q.agrees c hc)⟩

/-- This pass allocates carriers only. Every original declaration,
including declarations skipped here, goes to the actual file linker. -/
def prepareScope (target : Surface.Target) : Nat → Protected I heads → Scope → List Surface.Decl →
    Check (Protected I heads × Scope)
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
      let E := environment P.plan.ledger s.visible ds
      let key := s.key first.name.val
      match Source.elaborate s.path E ds with
      | .ok b =>
        let p := publication b
        unless availableTypes s ds && p.valid s do reject d.span "conflicting datatype publication"
        prepareScope target n (P.advance s key ds b) (s.install p d.val) rest
      | .error _ => (P.plan.elaborateIndexed s.path E ds).bind fun b => do
        let p := indexedPublication b.val
        unless availableTypes s ds && p.valid s do reject d.span "conflicting datatype publication"
        prepareScope target n (P.advanceIndexed s key ds b) (s.install p d.val) rest
    | _ => prepareScope target n P s rest

def prepareFiles (target : Surface.Target) (builtins : List TypeCtor) :
    Nat → Protected I heads → Registry → List Surface.File → Check (Protected I heads)
  | _, P, _, [] => .ok P
  | 0, _, _, f :: _ => reject (origin f) "datatype file budget exhausted"
  | n+1, P, reg, f :: fs => do
    let some p := pick reg (f :: fs) | reject (origin f) "cyclic datatype dependencies"
    let some name := moduleName p.file | reject (origin p.file) "invalid module name"
    let w := World.start {target, builtins, typeBindings := P.plan.mixedBuiltins} P.plan.types
    let start := fileScope reg w p.file name
    let (P', s) ← prepareScope target (4 * p.file.source.utf8ByteSize + 1) P start p.file.decls
    prepareFiles target builtins n P' ((name, ⟨s.exports, accessible reg s.requests, []⟩) :: reg) p.rest

def initialEnv (builtins : List TypeCtor) (external : Source.Env) : Check Source.Env := do
  unless validBuiltins builtins do reject default "invalid datatype built-ins"
  let mut E := external
  for c in builtins do
    if let some e := E.visible.lookup [c.name] then
      let binding : Publication := {types := [c], typeBindings := [(c.name, e)]}
      unless binding.validBindings {path := [], visible := .mk [] [] []} do
        reject default s!"invalid built-in type profile for {c.name}"
    else
      if c.numArity != 0 then reject default s!"missing numeric profile for {c.name}"
      let names := (List.range c.arity).map toString
      E := E.external [] c.name ⟨List.replicate c.arity .ty, names, []⟩
  return E

/-- Protect canonical library heads without injecting source spellings.
A later opaque declaration can bring a protected head into scope. -/
def prepareOver (target : Surface.Target) (I : TypeModel) (files : List Surface.File)
    (heads : List TypeCtor) (builtins : List TypeCtor := scalarTypes)
    (external : Source.Env := .initial) : Check (Protected I heads) :=
  (validateInputs files).bind fun _ => (initialEnv builtins external).bind fun E =>
    let start := Prepared.empty I {E with heads := heads ++ E.heads} builtins
    let init : Protected I heads := ⟨start, fun _ hc => List.mem_append_left _ hc, fun _ _ => rfl⟩
    prepareFiles target builtins files.length init [] files

/-- Supply the same unqualified built-ins as the combined policy. For
external numeric heads the client supplies the mixed argument order. -/
def prepare (target : Surface.Target) (I : TypeModel) (files : List Surface.File)
    (builtins : List TypeCtor := scalarTypes) (external : Source.Env := .initial) :
    Check Prepared :=
  (prepareOver target I files (builtins ++ external.heads) builtins external).map Protected.plan

variable {t : Surface.Target} {fs : List Surface.File} {cs : List TypeCtor} {E : Source.Env}
  {P : Prepared}

/-- Built-ins and all imported heads retain the caller's interpretations. -/
theorem prepare_agrees (hp : prepare t I fs cs E = .ok P) : Agrees (cs ++ E.heads) P.types I := by
  unfold prepare at hp
  cases e : prepareOver t I fs (cs ++ E.heads) cs E <;> simp [e, Except.map] at hp
  rename_i p; subst P; exact p.agrees

theorem prepare_external (hp : prepare t I fs cs E = .ok P) : Agrees E.heads P.types I :=
  fun c hc => prepare_agrees hp c (List.mem_append_right _ hc)

theorem prepare_builtins (hp : prepare t I fs cs E = .ok P) : Agrees cs P.types I :=
  fun c hc => prepare_agrees hp c (List.mem_append_left _ hc)

end Silmaril.Logic.Lem.Datatype.Adapter
