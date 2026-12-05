module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Defs
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch

open Silmaril.Cerberus.Bmc Preexec PreexecCat
open Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch
open Silmaril.Cerberus.Bmc.GlobalScalarInit (Projected Fragment cartesian Stage)

private theorem distinct (s : Shape) :
    s.global.aid .create ≠ s.global.aid .store ∧ s.global.aid .create ≠ s.body.guard.id ∧
    s.global.aid .create ≠ s.body.yes.id ∧ s.global.aid .create ≠ s.body.no.id ∧
    s.global.aid .create ≠ s.body.result.id ∧ s.global.aid .store ≠ s.body.guard.id ∧
    s.global.aid .store ≠ s.body.yes.id ∧ s.global.aid .store ≠ s.body.no.id ∧
    s.global.aid .store ≠ s.body.result.id ∧ s.body.guard.id ≠ s.body.yes.id ∧
    s.body.guard.id ≠ s.body.no.id ∧ s.body.guard.id ≠ s.body.result.id ∧
    s.body.yes.id ≠ s.body.no.id ∧ s.body.yes.id ≠ s.body.result.id ∧
    s.body.no.id ≠ s.body.result.id := by
  simpa [Admitted, carrier, List.nodup_cons, and_assoc] using s.admitted.1

theorem source_build (s : Shape) (thread : ThreadId) : (s.source thread).build = s.preexec := by
  obtain ⟨h01,h02,h03,h04,h05,_,_,_,_,_,_,_,_,_,_⟩ := distinct s
  simp [Shape.source, Projected.source, Projected.walk, Shape.preexec, Body.walk, Body.branch,
    Fragment.seq, cartesian, SourceInput.build, Projected.action, Projected.entry, Body.ctrl,
    loadAction, storeAction, Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h04, Ne.symm h05]

theorem ids_eq (s : Shape) : ids s.preexec = carrier s.global s.body := rfl

theorem ids_unique (s : Shape) : idsUnique s.preexec := s.admitted.1

private theorem index_cases (i : Fin Rows) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by
    have hi := i.isLt
    change i.val < 6 at hi
    omega
  change (i.val = (0 : Fin Rows).val ∨ i.val = (1 : Fin Rows).val ∨ i.val = (2 : Fin Rows).val ∨
    i.val = (3 : Fin Rows).val ∨ i.val = (4 : Fin Rows).val ∨ i.val = (5 : Fin Rows).val) at h
  simpa only [Fin.ext_iff] using h

theorem alternate_activity (s : Shape) (thread : ThreadId) (v : ReadValues) (i : Fin Rows) :
    (s.fixed thread v).active i = (match Row.ofIndex i with
        | .yes => s.body.taken v | .no => !s.body.taken v | _ => true) := by
  obtain ⟨h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45⟩ := distinct s
  rcases index_cases i with h|h|h|h|h|h <;> subst i <;>
    simp_all [Shape.fixed, ScalarRfSmt.decodedFixed, Shape.metadata, PreexecSmt.Metadata.fixed,
      PreexecCat.toEnv, activeB, allActions, Shape.preexec, Body.walk, Body.branch, Fragment.seq,
      Projected.action, Projected.entry, loadAction, storeAction, actionId, ids, Row.ofIndex, Rows,
      Bool.beq_eq_decide_eq, eq_comm]

theorem active_order (s : Shape) (v : ReadValues) :
    let entry := s.global.aid .store
    let arm := if s.body.taken v then s.body.yes.id else s.body.no.id
    diagnosticB s.preexec s.preexec.po v (fun _ => true) =
      [(entry, s.body.result.id), (entry, arm), (entry, s.body.guard.id),
       (arm, s.body.result.id), (s.body.guard.id, s.body.result.id), (s.body.guard.id, arm)] := by
  have h1 := alternate_activity s 0 v 1
  have h2 := alternate_activity s 0 v 2
  have h3 := alternate_activity s 0 v 3
  have h4 := alternate_activity s 0 v 4
  have h5 := alternate_activity s 0 v 5
  change activeB s.preexec v (s.global.aid .store) = true at h1
  change activeB s.preexec v s.body.guard.id = true at h2
  change activeB s.preexec v s.body.yes.id = s.body.taken v at h3
  change activeB s.preexec v s.body.no.id = !s.body.taken v at h4
  change activeB s.preexec v s.body.result.id = true at h5
  have hpo : s.preexec.po =
      [(s.global.aid .store, s.body.result.id), (s.global.aid .store, s.body.no.id),
       (s.global.aid .store, s.body.yes.id), (s.global.aid .store, s.body.guard.id),
       (s.body.no.id, s.body.result.id), (s.body.yes.id, s.body.result.id),
       (s.body.guard.id, s.body.result.id), (s.body.guard.id, s.body.no.id),
       (s.body.guard.id, s.body.yes.id)] := rfl
  rw [hpo]
  cases h : s.body.taken v <;> simp_all [diagnosticB]

theorem same_loc (s : Shape) (thread : ThreadId) :
    SameLoc.check (fun i => (s.event thread i).form.kind) (fun _ => s.global.span) (fun _ _ => true) = true := by
  have hs : s.global.span.contains s.global.span.base := by
    have hb := s.global.checked.2.1
    simp [SameLoc.Span.contains, Projected.span]
    omega
  have hb : ∀ i : Fin Rows, (s.event thread i).form.kind = .store ∨ (s.event thread i).form.kind = .load := by
    intro i
    rcases index_cases i with h|h|h|h|h|h <;> subst i <;> first | exact Or.inl rfl | exact Or.inr rfl
  unfold SameLoc.check
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  rcases hb i with hi|hi <;> rcases hb j with hj|hj <;>
    simp [SameLoc.checkPair, hi, hj, hs, BaseWitness.Kind.isRead, BaseWitness.Kind.isWrite]

theorem read_from (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows)
    (hw : s.Bounded thread v w) (r : ReadSite) :
    signed s.global (v.at r) ∧
      let src := w.rf r.index
      (src = 1 ∨ (src = 3 ∧ s.body.taken v = true) ∨ (src = 4 ∧ s.body.taken v = false)) ∧
        (s.scalarValues v).storePayload src = some (v.at r) := by
  let x := s.fixed thread v
  have hv := (BaseWitness.check_iff (x.witness w) x.active x.initial).mp hw.1
  have hread : (x.kind r.index).isRead = true := by cases r <;> rfl
  have hactive : x.active r.index = true := by
    rw [alternate_activity]
    cases r <;> rfl
  have h := hv.1 r.index ⟨hread, hactive⟩
  change (x.kind (w.rf r.index)).isWrite = true ∧ _ at h
  obtain ⟨hk, _, hp, ha⟩ := h
  have he : (x.value.readEqIndexed r.index (w.rf r.index)) = true := by
    simpa [x, Shape.fixed, ScalarRfSmt.decodedFixed, BaseWitness.ValueFacts.Allows, WitnessSmt.Fixed.witness] using hp
  change (_ && ScalarRfSmt.pairValue s.sites (s.scalarValues v) r.index (w.rf r.index)) = true at he
  have hv := (Bool.and_eq_true_iff.mp he).2
  have hr : (s.scalarValues v).readResult r.index = some (v.at r) := by cases r <;> rfl
  have hs : ScalarRfSmt.within s.sites r.index (v.at r) = decide (signed s.global (v.at r)) := by cases r <;> rfl
  cases hpv : (s.scalarValues v).storePayload (w.rf r.index) <;>
    simp [ScalarRfSmt.pairValue, hr, hpv, hs] at hv
  next z =>
    obtain ⟨hb, hz⟩ := hv
    refine ⟨hb, ?_, ?_⟩
    · change x.active (w.rf r.index) = true at ha
      rw [alternate_activity] at ha
      rcases index_cases (w.rf r.index) with hi|hi|hi|hi|hi|hi <;> rw [hi] at hpv ha ⊢ <;>
        simp_all [Shape.scalarValues, Shape.storePayload, Row.ofIndex, Rows]
    · simpa [hz] using hpv

theorem sequentialValues (s : Shape) (t : ThreadId) (v : ReadValues)
    (w : WitnessSmt.Choices Rows) (ok : s.Bounded t v w)
    (first : w.rf ReadSite.guard.index = 1)
    (final : w.rf ReadSite.result.index = if s.body.taken v then 3 else 4) :
    s.global.payload .store = some v.guard ∧
      v.result = (if v.guard == s.body.compare then s.body.yesValue else s.body.noValue) := by
  have g := (read_from s t v w ok .guard).2.2
  have r := (read_from s t v w ok .result).2.2
  change s.storePayload (w.rf ReadSite.guard.index) = some v.guard at g
  change s.storePayload (w.rf ReadSite.result.index) = some v.result at r
  rw [first] at g
  rw [final] at r
  refine ⟨g, ?_⟩
  change v.result = (if s.body.taken v then s.body.yesValue else s.body.noValue)
  cases h : s.body.taken v
  · rw [h] at r
    change some s.body.noValue = some v.result at r
    exact (Option.some.inj r).symm
  · rw [h] at r
    change some s.body.yesValue = some v.result at r
    exact (Option.some.inj r).symm

theorem recover_eq (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows)
    (hw : s.Bounded thread v w) : s.recover w = some v := by
  have hg := (read_from s thread v w hw .guard).2.2
  have hr := (read_from s thread v w hw .result).2.2
  change s.storePayload (w.rf ReadSite.guard.index) = some v.guard at hg
  change s.storePayload (w.rf ReadSite.result.index) = some v.result at hr
  cases v
  simp_all [Shape.recover]

theorem partition (s : Shape) (thread : ThreadId) (v : ReadValues) :
    (s.decodedMetadata thread v).checkPartition = true := by
  obtain ⟨h01,h02,h03,h04,h05,_,_,_,_,_,_,_,_,_,_⟩ := distinct s
  apply List.all_eq_true.mpr
  intro i _
  rcases index_cases i with h|h|h|h|h|h <;> subst i <;>
    simp_all [PreexecSmt.Metadata.candidate, Shape.decodedMetadata, Shape.metadata,
      Shape.event, Shape.preexec, Body.walk, Body.branch, Fragment.seq, loadAction, storeAction,
      actionId, ids, allActions, Projected.action, Projected.entry, Row.ofIndex, Rows,
      Bool.beq_eq_decide_eq, eq_comm]

theorem extract (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows)
    (h : s.Bounded thread v w) (display : Bool) :
    ∃ view, GenericExtraction.extract s.preexec v (s.candidate thread v w) display = .ok (.execution view) :=
  PreexecSmt.extract_of_passes (s.decodedMetadata thread v) v (partition s thread v) display w h

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch
