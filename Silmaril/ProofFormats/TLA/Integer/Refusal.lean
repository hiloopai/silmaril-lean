module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile.Defs
public meta import Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile.Defs
public meta import Silmaril.ProofFormats.TLA.Integer.Examples
public meta import Lean

/-! Shared refusal checks for the `SUFFICES`, `CASE` and `HAVE` examples.
Keep the original names without making the checks depend on the proofs of `Gap`. -/

namespace Silmaril.ProofFormats.TLA.Integer

open Silmaril.Logic.Temporal.TLA

namespace PlainSuffices.Examples

meta section

open Lean

/-- The kind of the front end's refusal of `text` with `edits`, in short. -/
public def refusedKind (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  let edited ← edits.foldlM (fun text (old, new) => Integer.Examples.edit text old new) text
  match Smt.Integer.Profile.prepareProof edited "Gap" with
  | .error (.frontEnd (.resolution d)) => return toExpr s!"resolution {reprStr d.kind}"
  | .error (.frontEnd (.definitionNotInScope _ name)) => return toExpr s!"definitionNotInScope {name}"
  | .error (.frontEnd (.unsupportedSuffices unit)) => return toExpr s!"unsupportedSuffices {unit}"
  | .error (.unsupportedStep unit) => return toExpr s!"unsupportedStep {unit}"
  | .error e => return toExpr (reprStr e)
  | .ok _ => throwError "expected the shared front end to refuse"

end

end PlainSuffices.Examples

namespace SequentSuffices.Examples

open Smt.Integer
open LeafScope (LeafPolicy)

/-- The client's refusal of a resolved proof under a policy. -/
@[expose] public def refusalWith (policy : LeafPolicy) (r : Profile.ResolvedProof) :
    Option Profile.Error :=
  match Profile.toProofWith policy r with
  | .ok _ => none
  | .error e => some e

end SequentSuffices.Examples

end Silmaril.ProofFormats.TLA.Integer
