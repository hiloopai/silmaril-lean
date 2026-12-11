module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read
public import Silmaril.Logic.Lem.Datatype.Source.Expression.Standard
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard

/-! # Composed source reader at a Standard declaration or the end of a link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
open Core Elaboration
open Classes.Reconstruction

namespace At
variable {target : Surface.Target} (p : Standard.Prepared target) (site : Mixed.WorldAt p.rules p.types)
  (ps : List String) (ns : Namespace)

def context : Classes.Adapter.Context :=
  (Classes.Adapter.inventory (p.classes.readNotes site.rules_eq) ns).context

theorem scalarTypes : site.world.types = Library.Scalar.types p.types :=
  site.types_eq.trans p.scalars.eq_types.symm

def scalars : Library.Adapter.Imports p.types site.world (scalarTypes p site) :=
  let i := cast (congrArg (Component (Library.Adapter.rules target p.types) p.rules) p.scalars.eq_types.symm)
    (p.scalarPart p.expressionPart)
  includeThrough (i.includes site.rules_eq (scalarTypes p site))
    (Library.Adapter.ownBasis target p.types)

def datatypes : Datatype.Adapter.Runtime p.groups site.world :=
  Datatype.Source.Expression.standardRuntime p (.refl _) site.world
    site.rules_eq site.types_eq

def kit := Sugar.Source.Meaning.kit p (.refl _) site.world
  site.rules_eq site.types_eq

abbrev config := p.sugar.config site.world.frame ns ps (kit p site)

abbrev forms : Forms ps :=
  let w := site.world
  let cls := Forms.sum (Classes.Reconstruction.Form w (context p site ns) ns ps) (Indexed.Form w (context p site ns) ns ps)
  let basic := Forms.sum (Inline.Form w target ns ps) (Mixed.forms (Mixed.standardAt p site) ps ns)
  let more := Forms.sum (Datatype.Source.Expression.Form p.groups.families ns ps)
    (Sugar.Source.Meaning.forms (O := (kit p site).observations) (config p site ps ns))
  (cls.sum (Literals.Form (scalars p site) (context p site ns) ns ps)).sum (basic.sum more)

def code : Handler (forms p site ps ns) (Site.Code site.world.frag) :=
  Handler.sum (Handler.sum (Handler.sum Classes.Reconstruction.code Indexed.code) Literals.code)
    (Handler.sum (Handler.sum Inline.code (Mixed.code (Mixed.standardAt p site) ps ns))
      (Handler.sum (Datatype.Source.Expression.code (datatypes p site))
        (Sugar.Source.Meaning.code (O := (kit p site).observations) (config p site ps ns))))

def ready : Condition (forms p site ps ns) site.world.frag :=
  Condition.sum (Condition.sum (Condition.sum Classes.Reconstruction.ready Indexed.ready) Literals.ready)
    (Condition.sum (Condition.sum Inline.ready (Mixed.ready (Mixed.standardAt p site) ps ns))
      (Condition.sum (Datatype.Source.Expression.published (datatypes p site))
        (Sugar.Source.Meaning.ready (O := (kit p site).observations) (config p site ps ns))))

/-- For a complete overwrite the Core term has no projection of the
original record. Recover that operand at the nominal type. It must
pass the same recursive reader as each written field. -/
def records (go : Recur site.world ns ps) :
    Proposer site.world (X := Datatype.Source.Expression.Form p.groups.families ns ps)
      (Datatype.Source.Expression.code (datatypes p site)) (Datatype.Source.Expression.published (datatypes p site)) :=
  let offer := Datatype.Source.Expression.records (ps := ps) (datatypes p site) ns
  fun q t => offer q t <|> match q, t with
    | ⟨ls, Γ, .record (some old) fs, a⟩, t => do
      let some (label, _) := fs.head? | none
      let some k := Datatype.Adapter.fieldKey ns label | none
      let some row := Datatype.Source.Expression.rowAt? p.groups k a | none
      let b := row.layout.self
      let .ok u := (go ls Γ old (some b)).bind (requireType old.span b) | none
      Datatype.Source.Expression.record? (datatypes p site) row fs (some old) t (some u.term)
    | _, _ => none

/-- Grouped class calls recover operands when the head is ambiguous.
For inlines in compound claims the clause hook preserves the payload
parameters of nullary constructors chosen by universal closure. -/
def proposer (fuel : Nat) : Proposer site.world (code p site ps ns) (ready p site ps ns) :=
  let w := site.world
  let hr := site.rules_eq
  let hd := site.types_eq
  let hook := p.hooks.runGroup w hr hd
  let go := synthUsing w (clauseHookKeys fuel w hook) ns ps fuel
  let cls := Classes.Reconstruction.proposer w (context p site ns) ns (ps := ps) fuel
  let call := Indexed.proposer w (context p site ns) ns (ps := ps) fuel
  let basic := (Inline.proposer target go).sum (Mixed.proposer (Mixed.standardAt p site) ps ns fuel)
  let sug := Sugar.Source.Meaning.standard p (.refl _) w hr hd ns ps
  let more := (records p site ps ns go).sum fun q u => if Sugar.Adapter.handles q.node then sug q u else none
  let lits := Literals.proposer (scalars p site) (context p site ns) ns (ps := ps) fuel
  ((cls.sum call).sum lits).sum (basic.sum more)

/-- Check an open expression, including callbacks in new local scopes. -/
def reader (fuel := 256) : Reader site.world ns (code p site ps ns) (ready p site ps ns) :=
  read _ _ _ _ (proposer p site ps ns fuel).step fuel

end At

variable {target : Surface.Target} {ss : Sources} (d : Standard.Linked target ss)
  (ps : List String) (ns : Namespace)

abbrev finalWorld := Mixed.finalWorld d.development

abbrev context := At.context d.prepared (finalWorld d) ns
theorem scalarTypes : d.development.world.types = Library.Scalar.types d.prepared.types :=
  At.scalarTypes d.prepared (finalWorld d)
abbrev scalars := At.scalars d.prepared (finalWorld d)
abbrev datatypes := At.datatypes d.prepared (finalWorld d)
abbrev kit := At.kit d.prepared (finalWorld d)
abbrev config := At.config d.prepared (finalWorld d) ps ns
abbrev forms : Forms ps := At.forms d.prepared (finalWorld d) ps ns
abbrev code : Handler (forms d ps ns) (Site.Code d.development.world.frag) := At.code d.prepared (finalWorld d) ps ns
abbrev ready : Condition (forms d ps ns) d.development.world.frag := At.ready d.prepared (finalWorld d) ps ns
abbrev records := At.records d.prepared (finalWorld d) ps ns
abbrev proposer := At.proposer d.prepared (finalWorld d) ps ns

def reader (fuel := 256) : Reader d.development.world ns (code d ps ns) (ready d ps ns) :=
  At.reader d.prepared (finalWorld d) ps ns fuel

abbrev Certificate (path : Key) (sig : Elaboration.Signature) :=
  Definition d.development path sig (code d sig.params) (ready d sig.params)

def public? (path : Key) (sig : Elaboration.Signature) (fuel := 256) :
    Option (Certificate d path sig) :=
  definition? d.development path sig _ _ (fun ns => (proposer d sig.params ns fuel).step) fuel

/-- Keep the actual job, including its namespace and located RHS. For
an unsigned job the linked symbol gives the scheme. Written variables
fix the parameter names in source order. -/
def job? {k ns spec rhs} (mem : Job.definition k ns spec rhs ∈ d.development.files.jobs)
    (fuel := 256) :
    Option (Σ sig, {u : Certificate d k sig //
      Job.definition u.value.key u.ns u.spec u.rhs = Job.definition k ns spec rhs}) := do
  let chosen : Option Elaboration.Signature := match spec with
    | some s => some s
    | none => do
      let some ⟨s, _⟩ := d.development.world.lookup k | none
      let names := annotationParams rhs.val
      let ps := if names.isEmpty then inferredNames s.arity else names
      if h : s.arity = ps.length then some (asSignature ps s h).val else none
  let some sig := chosen | none
  let some v := Shallow.value? d.development k sig.scheme | none
  if eq : v.key = k then
    if ok : (spec = none ∨ spec = some sig) ∧ (d.development.world.bodyAt v.key).isSome then
      let r ← reader d sig.params ns fuel [] Fin.elim0 rhs.val (v.saved ok.2)
      return ⟨sig, ⟨v, ns, spec, rhs, eq.symm ▸ mem, ok.1, ok.2, r⟩,
        congrArg (fun key => Job.definition key ns spec rhs) eq⟩
    else none
  else none

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
