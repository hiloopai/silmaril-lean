module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt

open Preexec Silmaril.Logic.Smt

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Core.Dynamics.Env}
  {p : Prepared file conversion fn o ambient} {thread : Nat}

/-- The read variable is disjoint from all witness slots; declarations
precede assertions and the single check-sat. -/
theorem wellFormed (g : Profile p thread) : g.script.wellFormed = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.wellFormed g

/-- Every assertion evaluates to a Boolean under the declaration defaults. -/
theorem wellSorted (g : Profile p thread) : g.script.wellSorted = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.wellSorted g

/-- All emitted terms, including the pinned CAT block, have the stated bounded
semantics in the same model. The RF slice excludes unspecified writes. -/
theorem holds_iff (g : Profile p thread) (ρ : Model) :
    g.script.Holds ρ ↔ Sorted (Rows p thread) ρ ∧ ∃ hr : @WitnessSmt.InRange (Rows p thread) ρ,
      g.Bounded (WitnessSmt.decode ρ hr) (WitnessSmt.readInt ρ readName) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.holds_iff g ρ

/-- The encoder preserves a selector in range at every declared vertex. -/
theorem encode_inRange {n : Nat} (w : WitnessSmt.Choices n) (z : Int) :
    @WitnessSmt.InRange n (encode w z) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.encode_inRange w z

/-- An encoded witness is a model of the emitted script exactly when it passes
the bounded condition with this read integer. -/
theorem holds_encode_iff (g : Profile p thread) (w : WitnessSmt.Choices (Rows p thread)) (z : Int) :
    g.script.Holds (encode w z) ↔ g.Bounded w z :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.holds_encode_iff g w z

/-- The finite selector order preserves both prefix action IDs and the actual load ID. -/
theorem carrier_ids (p : Prepared file conversion fn o ambient) (thread : Nat) :
    ids (p.preexec thread) = [p.global.aid .create, p.global.aid .store, p.id] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.carrier_ids p thread

/-- The derived metadata marks exactly the initial create as initial. -/
theorem partition (g : Profile p thread) (z : Int) : (g.decodedMetadata z).checkPartition = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.partition g z

/-- Only the ordinary store can supply the sole read; its checked payload fixes the result. -/
theorem bounded_read (g : Profile p thread) (w : WitnessSmt.Choices (Rows p thread)) (z : Int)
    (h : g.Bounded w z) (r : Fin (Rows p thread)) (hr : r.val = 2) :
    (w.rf r).val = 1 ∧ z = p.global.sourceDecl.shape.literal :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.bounded_read g w z h r hr

/-- A satisfying model determines the observed read integer and selects the
ordinary prefix store at vertex 1 for the load at vertex 2. -/
theorem readout (g : Profile p thread) {ρ : Model} (h : g.script.Holds ρ) :
    ∃ hr : @WitnessSmt.InRange (Rows p thread) ρ,
      let w := WitnessSmt.decode ρ hr
      let z := WitnessSmt.readInt ρ readName
      g.Bounded w z ∧ z = p.global.sourceDecl.shape.literal ∧
        ∃ r : Fin (Rows p thread), r.val = 2 ∧ (w.rf r).val = 1 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.readout g h

/-- The unchanged generic extractor accepts the candidate decoded from the
same satisfying model. A reported UB pair is not a witness rejection. -/
theorem extract_decoded (g : Profile p thread) (display : Bool) {ρ : Model} (h : g.script.Holds ρ) :
    ∃ (hr : @WitnessSmt.InRange (Rows p thread) ρ) (view : GenericExtraction.ExecutionView),
      let w := WitnessSmt.decode ρ hr
      let z := WitnessSmt.readInt ρ readName
      z = p.global.sourceDecl.shape.literal ∧
      GenericExtraction.extract (p.preexec thread) () (g.candidate w z) display = .ok (.execution view) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.extract_decoded g display h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt
