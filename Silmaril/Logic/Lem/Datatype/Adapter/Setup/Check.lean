module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Defs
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
  nested := P.nested
  realizesNested := (P.rebase _ (fun c hc =>
    b.checked.agrees P.types c (Source.Groups.heads b.declared hc))).realizesNested
  coversNested g hg := List.mem_append_right _ (Source.Groups.heads b.declared (P.coversNested g hg))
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
    coversNested := fun g hg => sub (R.coversNested g hg)
    indexed := ⟨k, P.ledger, b.schema, P.prior⟩ :: P.indexed
    realizesIndexed := List.forall_mem_cons.mpr ⟨b.labels.realizes _ _ (batch.property _ P.realizesPrior), R.realizesIndexed⟩
    coversIndexed := List.forall_mem_cons.mpr ⟨fun _ hc => hc, fun g hg _ hc => sub (P.coversIndexed g hg hc)⟩ }
  ⟨plan, fun _ hc => sub (Q.within hc), fun c hc => (agree c (Q.within hc)).trans (Q.agrees c hc)⟩

/-- Allocate a single iterated family without treating a recursive
argument as an external type. The source binding and freshness ledger
survive subsequent ordinary, indexed and nested groups. -/
def Protected.advanceNested (Q : Protected I heads) (s : Scope) (d : Surface.TypeDef)
    (a : Nested.Checked s.path (environment Q.plan.ledger s.visible [d]) d) : Protected I heads :=
  let b := a.val
  let S := b.family
  let P := Q.plan
  let D := S.install P.types
  have agree : Agrees P.ledger.heads D P.types := S.agrees _ a.property.fresh
  let R := P.rebase D agree
  let pub := Nested.Link.publication b
  let added := pub.typeBindings.map fun (x, e) => (s.key x, e)
  let ledger : Source.Env := {b.scope with visible := added ++ P.ledger.visible, heads := S.head :: P.ledger.heads}
  have sub : P.ledger.heads ⊆ ledger.heads := fun _ hc => List.mem_cons_of_mem _ hc
  let g : Iterated := ⟨P.ledger, S, fun i => (b.constructors.get i).1.val⟩
  let plan : Prepared := { R with
    ledger
    covers := fun g hg _ hc => sub (R.covers g hg hc)
    coversIndexed := fun g hg _ hc => sub (R.coversIndexed g hg hc)
    nested := g :: R.nested
    realizesNested := List.forall_mem_cons.mpr ⟨S.realizes _, R.realizesNested⟩
    coversNested := List.forall_mem_cons.mpr ⟨.head _, fun g hg => sub (R.coversNested g hg)⟩ }
  ⟨plan, fun _ hc => sub (Q.within hc), fun c hc => (agree c (Q.within hc)).trans (Q.agrees c hc)⟩

def Protected.iterated? (Q : Protected I heads) (s : Scope) (ds : List Surface.TypeDef) :
    Option (Protected I heads × Publication) := do
  let [d] := ds | none
  let some a := (Nested.check s.path (environment Q.plan.ledger s.visible [d]) d).toOption | none
  unless (Nested.Link.dimensions a.val.family.layout).any (fun row => row.any (· ≥ 2)) do none
  return (Q.advanceNested s d a, Nested.Link.publication a.val)

/-- Thread auxiliary data through the existing dependency and module walk.
The ordinary pass carries just the protected plan. -/
structure Scan (I : TypeModel) (heads : List TypeCtor) (α : Type 1) where
  get : α → Protected I heads
  put : α → Protected I heads → α
  other : α → Scope → Surface.Decl → Check α

abbrev Scan.plain : Scan I heads (Protected I heads) :=
  ⟨fun p => p, fun _ p => p, fun p _ _ => .ok p⟩

/-- A read-only observer sees precisely the prefix before a skipped declaration. -/
def Scan.observe {β : Type} (f : Prepared → Scope → Surface.Decl → β → Check β) :
    Scan I heads (Protected I heads × β) :=
  ⟨Prod.fst, fun x p => (p, x.2), fun x s d => (f x.1.plan s d x.2).map (x.1, ·)⟩

variable {α : Type 1}

/-- This pass allocates carriers only. Every original declaration,
including declarations skipped here, goes to the actual file linker. -/
@[specialize] def scanScope (scan : Scan I heads α) (target : Surface.Target) :
    Nat → α → Scope → List Surface.Decl → Check (α × Scope)
  | _, P, s, [] => .ok (P, s)
  | 0, _, _, d :: _ => reject d.span "datatype preparation depth exhausted"
  | n+1, P, s, d :: rest => do
    match d.val with
    | .moduleDef x body =>
      let (P', child) ← scanScope scan target n P (s.enter x.val) body
      scanScope scan target n P' (s.leave x.val child) rest
    | .modules .. | .moduleAlias .. =>
      (action n target s d.span d.val).bind fun next =>
        scanScope scan target n P next.val.1 rest
    | .types ds =>
      let Q := scan.get P
      let some first := ds.head? | reject d.span "empty type declaration"
      let E := environment Q.plan.ledger s.visible ds
      let key := s.key first.name.val
      match Source.elaborate s.path E ds with
      | .ok b =>
        let p := publication b
        unless availableTypes s ds && p.valid s do reject d.span "conflicting datatype publication"
        scanScope scan target n (scan.put P (Q.advance s key ds b)) (s.install p d.val) rest
      | .error _ => match Q.plan.elaborateIndexed s.path E ds with
        | .ok b =>
          let p := indexedPublication b.val
          unless availableTypes s ds && p.valid s do reject d.span "conflicting datatype publication"
          scanScope scan target n (scan.put P (Q.advanceIndexed s key ds b)) (s.install p d.val) rest
        | .error err =>
          let some (q, p) := Q.iterated? s ds | .error err
          unless availableTypes s ds && p.valid s do reject d.span "conflicting datatype publication"
          scanScope scan target n (scan.put P q) (s.install p d.val) rest
    | _ => (scan.other P s d).bind fun q => scanScope scan target n q s rest

abbrev prepareScope := scanScope (Scan.plain (I := I) (heads := heads))

@[specialize] def scanFiles (scan : Scan I heads α) (target : Surface.Target) (builtins : List TypeCtor) :
    Nat → α → Registry → List Surface.File → Check α
  | _, P, _, [] => .ok P
  | 0, _, _, f :: _ => reject (origin f) "datatype file budget exhausted"
  | n+1, P, reg, f :: fs => do
    let some p := pick reg (f :: fs) | reject (origin f) "cyclic datatype dependencies"
    let some name := moduleName p.file | reject (origin p.file) "invalid module name"
    let q := (scan.get P).plan
    let w := World.start {target, builtins, typeBindings := q.mixedBuiltins} q.types
    let start := fileScope reg w p.file name
    let (P', s) ← scanScope scan target (4 * p.file.source.utf8ByteSize + 1) P start p.file.decls
    scanFiles scan target builtins n P' ((name, ⟨s.exports, accessible reg s.requests, []⟩) :: reg) p.rest

abbrev prepareFiles := scanFiles (Scan.plain (I := I) (heads := heads))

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
