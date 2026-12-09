module

public import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Proofs.Cerberus.Bmc.InitializedCandidate.Correctness
import Silmaril.Proofs.Cerberus.Bmc.InitializedCandidate.Recovery

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedCandidate

open Core Preexec PreexecCat CoreVariadic
open Silmaril.Logic.Smt

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}

theorem Profile.initializer_exact (p : Profile σ param input keys e) : p.row = ⟨param, input⟩ :=
  ((ScalarParamInit.project_iff param input p.row).mp p.projected).2.2

/-- The combined carrier prepends precisely the projected row and retains
unique IDs. No ordinary action or edge is rewritten by the attachment. -/
theorem Profile.carrier (p : Profile σ param input keys e) :
    p.metadata.preexec.initialActions = [p.row.action] ∧
    ids p.metadata.preexec = ScalarParamInit.initId :: ids p.body.metadata.preexec ∧
    idsUnique p.metadata.preexec :=
  Proofs.Cerberus.Bmc.InitializedCandidate.carrier p

theorem Profile.ordinary_actions (p : Profile σ param input keys e) :
    p.metadata.preexec.actions = p.body.metadata.preexec.actions := rfl

theorem Profile.raw_edges (p : Profile σ param input keys e) (r : RawPrimitive) :
    p.metadata.preexec.rawEdges r = p.body.metadata.preexec.rawEdges r := by
  cases r <;> rfl

theorem Profile.lift_injective (p : Profile σ param input keys e) : Function.Injective p.lift :=
  fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))

theorem Profile.lift_action (p : Profile σ param input keys e) (i : Vertex p.body.metadata.preexec) :
    actionId p.metadata.preexec (p.lift i) = actionId p.body.metadata.preexec i := rfl

theorem Profile.lift_active (p : Profile σ param input keys e) (v : σ) (i : Vertex p.body.metadata.preexec) :
    activeB p.metadata.preexec v (actionId p.metadata.preexec (p.lift i)) =
      activeB p.body.metadata.preexec v (actionId p.body.metadata.preexec i) :=
  Proofs.Cerberus.Bmc.InitializedCandidate.lift_active p v i

theorem Profile.initial_event (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) : (p.fixed v obs loc).event p.init = p.row.event := rfl

theorem Profile.initial_active (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) : (p.fixed v obs loc).active p.init = true := rfl

theorem Profile.lifted_pairs (p : Profile σ param input keys e) :
    p.table.pairs = p.body.table.pairs.map p.liftPair := rfl

theorem Profile.no_init_copy (p : Profile σ param input keys e) (q : Vertex p.metadata.preexec × Vertex p.metadata.preexec)
    (h : q ∈ p.table.pairs) : q.1 ≠ p.init ∧ q.2 ≠ p.init :=
  Proofs.Cerberus.Bmc.InitializedCandidate.no_init_copy p q h

theorem Profile.ordinary_store_coverage (p : Profile σ param input keys e) (r : Vertex p.metadata.preexec)
    (hr : r ≠ p.init) (hk : (p.metadata.entry r).form.kind = .store) : ∃ l, (l, r) ∈ p.table.pairs :=
  Proofs.Cerberus.Bmc.InitializedCandidate.ordinary_store_coverage p r hr hk

theorem Profile.wellFormed (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) : (p.scriptAt v obs loc).wellFormed = true :=
  ScalarRfScript.context_wellFormed _ _

theorem Profile.wellSorted (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) : (p.scriptAt v obs loc).wellSorted = true :=
  Proofs.Cerberus.Bmc.InitializedCandidate.wellSorted p v obs loc

theorem Profile.holds_base_iff (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (ρ : Model) : (p.scriptAt v obs loc).Holds ρ ↔
    (p.base v obs loc).Holds ρ ∧ (ScalarRfScript.decodeValues _ ρ).storePayload p.init = some input.specifiedInteger :=
  (Proofs.Cerberus.Bmc.InitializedCandidate.holds_base_iff p v obs loc ρ).trans (by rw [p.initializer_exact])

/-- Exactly the existing bounded witness-and-copy checks plus the initializer
payload equation, in one model. There is no inferred memory execution. -/
theorem Profile.holds_iff (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (ρ : Model) : (p.scriptAt v obs loc).Holds ρ ↔
    (ScalarRfScript.Sorted (ids p.metadata.preexec).length ρ ∧
      ∃ hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ,
        WitnessSmt.Passes (ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed v obs loc) (ScalarRfScript.decodeValues _ ρ))
          (WitnessSmt.decode ρ hr) ∧
        (ScalarRfScript.decodeValues _ ρ).Copies (p.fixed v obs loc).active p.table.pairs) ∧
    (ScalarRfScript.decodeValues _ ρ).storePayload p.init = some input.specifiedInteger := by
  rw [p.holds_base_iff, Profile.base, ScalarRfScript.holds_iff p.table v (p.sites obs) (p.fixed v obs loc) rfl]

/-- The executable entry point emits this very script only after the
supplied spans pass `SameLoc.build`. -/
theorem Profile.emits_iff (p : Profile σ param input keys e) (v : σ) (obs : Inputs p) (s : Script) :
    p.script v obs = some s ↔ ∃ loc, p.location obs = some loc ∧ p.scriptAt v obs loc = s :=
  Option.map_eq_some_iff

/-- If a motif load selects the generated initializer, the read and its
active copy destination both have the supplied initializer integer. -/
theorem Profile.copy_from_init (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (r s : Vertex p.metadata.preexec)
    (hm : (r, s) ∈ p.table.pairs) (ha : (p.fixed v obs loc).active s = true) (hrf : w.rf r = p.init)
    (hp : WitnessSmt.Passes (ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed v obs loc) values) w)
    (hc : values.Copies (p.fixed v obs loc).active p.table.pairs)
    (hi : values.storePayload p.init = some p.row.input.specifiedInteger) :
    values.readResult r = some p.row.input.specifiedInteger ∧
      values.storePayload s = some p.row.input.specifiedInteger :=
  Proofs.Cerberus.Bmc.InitializedCandidate.copy_from_init p v obs loc w values r s hm ha hrf hp hc hi

/-- Satisfiability of the emitted script, using the matrix returned by the
checked span builder, not an arbitrary location relation. -/
theorem Profile.sat_iff (p : Profile σ param input keys e) (v : σ) (obs : Inputs p) (s : Script)
    (hs : p.script v obs = some s) : s.Sat ↔
    ∃ loc, p.location obs = some loc ∧ ∃ w values, p.Bounded v obs loc w values :=
  Proofs.Cerberus.Bmc.InitializedCandidate.sat_iff p v obs s hs

/-- The combined carrier's reserved initial role matches its partition. -/
theorem Profile.decoded_partition (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) :
    (p.decodedMetadata v obs loc values).checkPartition = true :=
  Proofs.Cerberus.Bmc.InitializedCandidate.partition p v obs loc values

/-- Recover full-carrier choices and scalar cells, then apply the pinned
ID-level generic extractor. The model evidence remains unmasked, including
RF from initial vertices; report visibility is applied only by `extract`. -/
theorem Profile.extract_decoded (p : Profile σ param input keys e) (v : σ) (obs : Inputs p) (s : Script)
    (hs : p.script v obs = some s) (ρ : Model) (hm : s.Holds ρ) (display : Bool) :
    ∃ loc, p.location obs = some loc ∧
      ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (view : GenericExtraction.ExecutionView),
        let w := WitnessSmt.decode ρ hr
        let values := ScalarRfScript.decodeValues (ids p.metadata.preexec).length ρ
        WitnessSmt.Represents ρ w ∧ p.Bounded v obs loc w values ∧
          GenericExtraction.extract p.metadata.preexec v ((p.decodedMetadata v obs loc values).candidate w)
            display = .ok (.execution view) :=
  Proofs.Cerberus.Bmc.InitializedCandidate.extract_decoded p v obs s hs ρ hm display

end Silmaril.Cerberus.Bmc.InitializedCandidate
