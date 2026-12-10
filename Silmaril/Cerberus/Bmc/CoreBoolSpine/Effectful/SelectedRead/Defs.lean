module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Metadata.Defs
public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead

open Core Core.Dynamics Preexec PreexecCat CoreActionMetadata CheckedMetadata
open PreexecSmt.FiniteValuations Silmaril.Logic.Smt

/-- Parameters of a direct Boolean-symbol conditional. The false arm is pure.
The classifier checks operand shapes only. -/
structure Source (a : Type) where
  input : Sym
  ptr : Sym
  ty : Ctype
  order : MemoryOrder
  pol : Core.Polarity
  loc : Loc
  payload : a
  otherwise : ConcreteSelection.TypedPure
  branchAnn : List Annot := []
  guardAnn : List Annot := []
  loadAnn : List Annot := []
  typeAnn : List Annot := []
  ptrAnn : List Annot := []
  pureAnn : List Annot := []

variable {a : Type}

def Source.load (s : Source a) : PolarizedAction Codec.wireModel a BaseType Sym :=
  .mk s.pol (.mk s.loc s.payload (.load (.mk s.typeAnn .ctype (.val (.ctype s.ty)))
    (.mk s.ptrAnn (.object .pointer) (.sym s.ptr)) s.order))

def Source.expr (s : Source a) : Expr Codec.wireModel a BaseType Sym :=
  .mk s.branchAnn (.if_ (.mk s.guardAnn .boolean (.sym s.input))
    (.mk s.loadAnn (.action s.load)) (.mk s.pureAnn (.pure s.otherwise)))

/-- Restrict the models of the existing script to the supplied input.
Test the actual Boolean cell, since decoding an ill-sorted cell defaults to false. -/
def AtInput (r : Result Codec.wireModel a)
    (loc : Cat.Matrix (ids r.generated.preexec).length)
    (val : BaseWitness.ValueFacts (ids r.generated.preexec).length) (b : Bool) (ρ : Model) : Prop :=
  (Selected.script (r.metadata loc val)).Holds ρ ∧ ρ (Selected.tagName 0) = .bool b

/-- Exact lexical and Preexec selection. The static row remains present even
when the trace and the list of active IDs are empty. -/
structure Readout (s : Source a) (r : Result Codec.wireModel a)
    (file : Program) (env : Env) (fuel : Nat) (b : Bool) (ρ : Model) : Prop where
  keys : r.plan.keys = [s.input]
  decoded : Selected.decodeTags r.plan.keys.length ρ = fun _ => b
  guard : r.plan.guard (Selected.decodeTags r.plan.keys.length ρ) = b
  eval : evalUpdate ∅ fuel file (.mk s.guardAnn () (.sym s.input)) env = .ok (boolean b)
  trace : ∀ visits, InitializedGuardReadout.Trace file fuel (fun _ => none) env [] s.expr visits ↔
    visits = if b then [(([0], s.load), env)] else []
  origin : occurrences [] s.expr = [([0], s.load)]
  rows : r.generated.rows = [([0], ⟨0, polarityTag s.pol, .load (orderTag s.order)⟩)]
  inventory : ids r.generated.preexec = [0]
  active : (ids r.generated.preexec).filter
    (activeB r.generated.preexec (Selected.decodeTags r.plan.keys.length ρ)) = if b then [0] else []
  vertex : ∀ i : Vertex r.generated.preexec,
    actionId r.generated.preexec i = 0 ∧
    r.generated.entry i = ⟨0, polarityTag s.pol, .load (orderTag s.order)⟩ ∧
    ∀ loc val, ((r.metadata loc val).event i = ⟨.ordinary 0, .load (orderTag s.order)⟩) ∧
      ((r.metadata loc val).fixed (Selected.decodeTags r.plan.keys.length ρ)).active i = b

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead
