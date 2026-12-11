module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Read

/-! # Composed source reader for a complete Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
open Core Elaboration

variable {target : Surface.Target} {ss : Sources} (d : Standard.Linked target ss)
  (ps : List String) (ns : Namespace)

def context : Classes.Adapter.Context :=
  (Classes.Adapter.inventory (d.prepared.classes.readNotes d.development.files.extension.rules_eq) ns).context

def forms : Forms ps :=
  Forms.sum (Classes.Reconstruction.Form d.development.world (context d ns) ns ps)
    (Forms.sum (Inline.Form d.development.world target ns ps) (Mixed.forms (Mixed.standard d) ps ns))

def code : Handler (forms d ps ns) (Site.Code d.development.world.frag) :=
  Handler.sum Classes.Reconstruction.code (Handler.sum Inline.code (Mixed.code (Mixed.standard d) ps ns))

def ready : Condition (forms d ps ns) d.development.world.frag :=
  Condition.sum Classes.Reconstruction.ready (Condition.sum Inline.ready (Mixed.ready (Mixed.standard d) ps ns))

/-- Ordinary rules are tried by the shared reader. Among extensions,
check constrained references before selected inlines, then cases and vectors. -/
def proposer (fuel : Nat) : Proposer d.development.world (code d ps ns) (ready d ps ns) :=
  let go := synthUsing d.development.world (d.prepared.hooks.runGroup d.development.world
    d.development.files.extension.rules_eq d.development.files.extension.types_eq) ns ps fuel
  let cls := Classes.Reconstruction.proposer d.development.world (context d ns) ns (ps := ps) fuel
  cls.sum ((Inline.proposer target go).sum (Mixed.proposer (Mixed.standard d) ps ns fuel))

/-- Check an open expression, including callbacks in new local scopes. -/
def reader (fuel := 256) : Reader d.development.world ns (code d ps ns) (ready d ps ns) :=
  read _ _ _ _ (proposer d ps ns fuel).step fuel

abbrev Certificate (path : Key) (sig : Elaboration.Signature) :=
  Definition d.development path sig (code d sig.params) (ready d sig.params)

def public? (path : Key) (sig : Elaboration.Signature) (fuel := 256) :
    Option (Certificate d path sig) :=
  definition? d.development path sig _ _ (fun ns => (proposer d sig.params ns fuel).step) fuel

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
