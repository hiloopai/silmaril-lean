module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read
public import Silmaril.Logic.Lem.Datatype.Source.Expression.Standard
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard

/-! # Composed source reader for a complete Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
open Core Elaboration
open Classes.Reconstruction

variable {target : Surface.Target} {ss : Sources} (d : Standard.Linked target ss)
  (ps : List String) (ns : Namespace)

def context : Classes.Adapter.Context :=
  (Classes.Adapter.inventory (d.prepared.classes.readNotes d.development.files.extension.rules_eq) ns).context

theorem scalarTypes : d.development.world.types = Library.Scalar.types d.prepared.types :=
  d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm

def scalars : Library.Adapter.Imports d.prepared.types d.development.world (scalarTypes d) :=
  let p := d.prepared
  let i := cast (congrArg (Component (Library.Adapter.rules target p.types) p.rules) p.scalars.eq_types.symm)
    (p.scalarPart p.expressionPart)
  includeThrough (i.includes d.development.files.extension.rules_eq (scalarTypes d))
    (Library.Adapter.ownBasis target p.types)

def datatypes : Datatype.Adapter.Runtime d.prepared.groups d.development.world :=
  Datatype.Source.Expression.standardRuntime d.prepared (.refl _) d.development.world
    d.development.files.extension.rules_eq d.development.files.extension.types_eq

def kit := Sugar.Source.Meaning.kit d.prepared (.refl _) d.development.world
  d.development.files.extension.rules_eq d.development.files.extension.types_eq

abbrev config := d.prepared.sugar.config d.development.world.frame ns ps (kit d)

abbrev forms : Forms ps :=
  let w := d.development.world
  let cls := Forms.sum (Classes.Reconstruction.Form w (context d ns) ns ps) (Indexed.Form w (context d ns) ns ps)
  let basic := Forms.sum (Inline.Form w target ns ps) (Mixed.forms (Mixed.standard d) ps ns)
  let more := Forms.sum (Datatype.Source.Expression.Form d.prepared.groups.families ns ps)
    (Sugar.Source.Meaning.forms (O := (kit d).observations) (config d ps ns))
  (cls.sum (Literals.Form (scalars d) (context d ns) ns ps)).sum (basic.sum more)

def code : Handler (forms d ps ns) (Site.Code d.development.world.frag) :=
  Handler.sum (Handler.sum (Handler.sum Classes.Reconstruction.code Indexed.code) Literals.code)
    (Handler.sum (Handler.sum Inline.code (Mixed.code (Mixed.standard d) ps ns))
      (Handler.sum (Datatype.Source.Expression.code (datatypes d))
        (Sugar.Source.Meaning.code (O := (kit d).observations) (config d ps ns))))

def ready : Condition (forms d ps ns) d.development.world.frag :=
  Condition.sum (Condition.sum (Condition.sum Classes.Reconstruction.ready Indexed.ready) Literals.ready)
    (Condition.sum (Condition.sum Inline.ready (Mixed.ready (Mixed.standard d) ps ns))
      (Condition.sum (Datatype.Source.Expression.published (datatypes d))
        (Sugar.Source.Meaning.ready (O := (kit d).observations) (config d ps ns))))

/-- For a complete overwrite the Core term has no projection of the
original record. Recover that operand at the nominal type. It must
pass the same recursive reader as each written field. -/
def records (go : Recur d.development.world ns ps) :
    Proposer d.development.world (X := Datatype.Source.Expression.Form d.prepared.groups.families ns ps)
      (Datatype.Source.Expression.code (datatypes d)) (Datatype.Source.Expression.published (datatypes d)) :=
  let offer := Datatype.Source.Expression.records (ps := ps) (datatypes d) ns
  fun q t => offer q t <|> match q, t with
    | ⟨ls, Γ, .record (some old) fs, a⟩, t => do
      let some (p, _) := fs.head? | none
      let some k := Datatype.Adapter.fieldKey ns p | none
      let some row := Datatype.Source.Expression.rowAt? d.prepared.groups k a | none
      let b := row.layout.self
      let .ok u := (go ls Γ old (some b)).bind (requireType old.span b) | none
      Datatype.Source.Expression.record? (datatypes d) row fs (some old) t (some u.term)
    | _, _ => none

/-- Ordinary rules are tried first. Grouped class calls recover every
operand when the hidden dictionary is ambiguous at the head alone. -/
def proposer (fuel : Nat) : Proposer d.development.world (code d ps ns) (ready d ps ns) :=
  let w := d.development.world
  let hr := d.development.files.extension.rules_eq
  let hd := d.development.files.extension.types_eq
  let go := synthUsing w (d.prepared.hooks.runGroup w hr hd) ns ps fuel
  let cls := Classes.Reconstruction.proposer w (context d ns) ns (ps := ps) fuel
  let call := Indexed.proposer w (context d ns) ns (ps := ps) fuel
  let basic := (Inline.proposer target go).sum (Mixed.proposer (Mixed.standard d) ps ns fuel)
  let sug := Sugar.Source.Meaning.standard d.prepared (.refl _) w hr hd ns ps
  let more := (records d ps ns go).sum fun q u => if Sugar.Adapter.handles q.node then sug q u else none
  let lits := Literals.proposer (scalars d) (context d ns) ns (ps := ps) fuel
  ((cls.sum call).sum lits).sum (basic.sum more)

/-- Check an open expression, including callbacks in new local scopes. -/
def reader (fuel := 256) : Reader d.development.world ns (code d ps ns) (ready d ps ns) :=
  read _ _ _ _ (proposer d ps ns fuel).step fuel

abbrev Certificate (path : Key) (sig : Elaboration.Signature) :=
  Definition d.development path sig (code d sig.params) (ready d sig.params)

def public? (path : Key) (sig : Elaboration.Signature) (fuel := 256) :
    Option (Certificate d path sig) :=
  definition? d.development path sig _ _ (fun ns => (proposer d sig.params ns fuel).step) fuel

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
