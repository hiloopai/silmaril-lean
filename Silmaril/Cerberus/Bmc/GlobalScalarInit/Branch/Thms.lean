module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Correctness
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Accepted

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch

open Preexec

/-- The generated raw source order passes the existing thread and dependency
filter exactly; guard evaluation is not part of that phase. -/
theorem Shape.source_build (s : Shape) (thread : ThreadId) : (s.source thread).build = s.preexec :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.source_build s thread

theorem Shape.ids_eq (s : Shape) : ids s.preexec = carrier s.global s.body :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.ids_eq s

theorem Shape.ids_unique (s : Shape) : idsUnique s.preexec :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.ids_unique s

/-- The whole carrier has one path-labelled occurrence per row, also for the
untaken arm. This association does not depend on any read valuation. -/
theorem Shape.occurrence_ids (s : Shape) :
    s.occurrences.map (Site.id ∘ Prod.snd) = ids s.preexec := rfl

/-- The signed guard value selects exactly one store, without changing the
carrier. The initial/prefix writes and both loads remain active. -/
theorem Shape.alternate_activity (s : Shape) (thread : ThreadId) (v : ReadValues) (i : Fin Rows) :
    (s.fixed thread v).active i = (match Row.ofIndex i with
      | .yes => s.body.taken v | .no => !s.body.taken v | _ => true) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.alternate_activity s thread v i

/-- The filtered order contains all six ordered pairs on the four active
ordinary sites. This is distinct from the nine raw `po` edges. -/
theorem Shape.active_order (s : Shape) (v : ReadValues) :
    let entry := s.global.aid .store
    let arm := if s.body.taken v then s.body.yes.id else s.body.no.id
    diagnosticB s.preexec s.preexec.po v (fun _ => true) =
      [(entry, s.body.result.id), (entry, arm), (entry, s.body.guard.id),
       (arm, s.body.result.id), (s.body.guard.id, s.body.result.id), (s.body.guard.id, arm)] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.active_order s v

theorem Shape.same_loc (s : Shape) (thread : ThreadId) :
    SameLoc.check (fun i => (s.event thread i).form.kind) (fun _ => s.global.span) (fun _ _ => true) = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.same_loc s thread

/-- In a passing witness each read is in range and takes the payload of the
actual selected specified write. Neither initial nor inactive writes can be
selected. This statement does not characterize all rejections by CAT. -/
theorem Shape.read_from (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows)
    (hw : s.Bounded thread v w) (r : ReadSite) :
    signed s.global (v.at r) ∧
      let src := w.rf r.index
      (src = 1 ∨ (src = 3 ∧ s.body.taken v = true) ∨ (src = 4 ∧ s.body.taken v = false)) ∧
        (s.scalarValues v).storePayload src = some (v.at r) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.read_from s thread v w hw r

/-- Every accepted bounded witness has the sequential RF sources. The statement
constrains the given witness, not an independently reconstructed one. -/
theorem Shape.acceptedReads (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows)
    (ok : s.Bounded thread v w) : w.rf ReadSite.guard.index = 1 ∧
      w.rf ReadSite.result.index = if s.body.taken v then 3 else 4 :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.acceptedReads s thread v w ok

/-- For a bounded witness whose guard reads the prefix store and whose final
load reads the taken store, the two read values agree with those sequential
payloads. Use `acceptedReads` to discharge the two RF premises for an
accepted bounded witness. -/
theorem Shape.sequentialValues (s : Shape) (t : ThreadId) (v : ReadValues)
    (w : WitnessSmt.Choices Rows) (ok : s.Bounded t v w)
    (first : w.rf ReadSite.guard.index = 1)
    (final : w.rf ReadSite.result.index = if s.body.taken v then 3 else 4) :
    s.global.payload .store = some v.guard ∧
      v.result = (if v.guard == s.body.compare then s.body.yesValue else s.body.noValue) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.sequentialValues s t v w ok first final

/-- The same RF choices determine the signed guard operand and result. -/
theorem Shape.recover_eq (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows)
    (hw : s.Bounded thread v w) : s.recover w = some v :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.recover_eq s thread v w hw

theorem Shape.partition (s : Shape) (thread : ThreadId) (v : ReadValues) :
    (s.decodedMetadata thread v).checkPartition = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.partition s thread v

/-- A bounded passing witness feeds the unchanged ordinary generic extractor.
The theorem does not claim that UB diagnostics are empty. -/
theorem Shape.extract (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows)
    (h : s.Bounded thread v w) (display : Bool) :
    ∃ view, GenericExtraction.extract s.preexec v (s.candidate thread v w) display = .ok (.execution view) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.extract s thread v w h display

end Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch
