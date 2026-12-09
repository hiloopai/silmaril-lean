module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged

open Silmaril.Logic.Smt

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Core.Dynamics.Env}
  {p : Prepared file conversion fn o ambient} {thread : Nat}

/-- Satisfaction projects to the legacy contract in the very same model.
The original selectors, clocks and signed-int read are not re-encoded. -/
theorem project (g : Profile p thread) (c : Compiled g) {ρ : Model} (h : (script g c).Holds ρ) :
    g.script.Holds ρ :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.staged_project g c h

/-- Every legacy model has a staged extension agreeing on all original
witness slots and on `global_read`. -/
theorem extend (g : Profile p thread) (c : Compiled g) {ρ : Model} (h : g.script.Holds ρ) :
    ∃ τ, (script g c).Holds τ ∧ FiniteGuarded.Staged.Agrees (declarations (Rows p thread)) ρ τ :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.staged_complete g c h

/-- Complete for the original bounded choice and read-value predicate. -/
theorem extend_encode (g : Profile p thread) (c : Compiled g) (w : WitnessSmt.Choices (Rows p thread)) (z : Int)
    (h : g.Bounded w z) :
    ∃ τ, (script g c).Holds τ ∧ FiniteGuarded.Staged.Agrees (declarations (Rows p thread)) (encode w z) τ :=
  extend g c ((Smt.holds_encode_iff g w z).mpr h)

/-- The sole load in the satisfying model selects the ordinary prefix
store, not the unspecified initialization. -/
theorem readout (g : Profile p thread) (c : Compiled g) {ρ : Model} (h : (script g c).Holds ρ) :
    ∃ hr : @WitnessSmt.InRange (Rows p thread) ρ,
      let w := WitnessSmt.decode ρ hr
      let z := WitnessSmt.readInt ρ readName
      g.Bounded w z ∧ z = p.global.sourceDecl.shape.literal ∧
        ∃ r : Fin (Rows p thread), r.val = 2 ∧ (w.rf r).val = 1 :=
  Smt.readout g (project g c h)

/-- The unchanged generic extractor consumes the staged script's original
model cells. The read remains the checked source literal. -/
theorem extract_decoded (g : Profile p thread) (c : Compiled g) (display : Bool) {ρ : Model}
    (h : (script g c).Holds ρ) :
    ∃ (hr : @WitnessSmt.InRange (Rows p thread) ρ) (view : GenericExtraction.ExecutionView),
      let w := WitnessSmt.decode ρ hr
      let z := WitnessSmt.readInt ρ readName
      z = p.global.sourceDecl.shape.literal ∧
      GenericExtraction.extract (p.preexec thread) () (g.candidate w z) display = .ok (.execution view) :=
  Smt.extract_decoded g display (project g c h)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged
