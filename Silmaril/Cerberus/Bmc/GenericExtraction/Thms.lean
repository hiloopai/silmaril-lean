module

public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
import Silmaril.Cerberus.Bmc.Cat.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.Thms
import Silmaril.Cerberus.Bmc.ConcreteRC11.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GenericExtraction

open Cat ConcreteRC11 Preexec PreexecCat

variable {σ : Type}

private theorem idInjective (p : Preexecution σ) (h : idsUnique p) :
    Function.Injective (actionId p) :=
  fun a b hab => Fin.ext (List.Nodup.eq_of_getElem_eq h a.isLt b.isLt hab)

/-- Transporting a pair to original IDs preserves and reflects membership. -/
theorem mem_projectEdges_iff (p : Preexecution σ) (h : idsUnique p)
    (es : List (Vertex p × Vertex p)) (a b : Vertex p) :
    (actionId p a, actionId p b) ∈ projectEdges p es ↔ (a, b) ∈ es := by
  simp [projectEdges, Prod.ext_iff, (idInjective p h).eq_iff]

theorem mem_guardTrue_iff (p : Preexecution σ) (h : idsUnique p) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (a : Vertex p) :
    actionId p a ∈ (footprint p v c display).guardTrue ↔
      (c.envForRC11 p v display).active a = true ∧ (c.event a).form.showInReport display = true := by
  simp [footprint, blockingEnv, (idInjective p h).eq_iff]

theorem mem_blockingRelation_iff (p : Preexecution σ) (h : idsUnique p) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (r : BaseRel) (a b : Vertex p) :
    (actionId p a, actionId p b) ∈ blockingRelation p v c display r ↔
      let η := c.envForRC11 p v display
      (η.active a = true ∧ (c.event a).form.showInReport display = true) ∧
      (η.active b = true ∧ (c.event b).form.showInReport display = true) ∧ η.baseRel r a b = true := by
  rw [blockingRelation, mem_projectEdges_iff p h, blockingPairs, Env.observe_iff]
  rfl

/-- Under the metadata check, the reported mask is precisely the source display
mask with the initial thread removed. Activity is independent of both. -/
theorem report_visible_eq (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (hp : c.checkPartition p = true) (display : Bool) (a : Vertex p) :
    (c.envForRC11 p v display).visible a =
      ((c.event a).form.showInReport display && ((c.event a).thread != .initial)) := by
  have flags := (by simpa [Candidate.checkPartition] using hp : ∀ a : Vertex p,
    ((c.event a).thread == .initial) = p.initialActions.any fun i => i.id == actionId p a) a
  change ((!(p.initialActions.any fun i => i.id == actionId p a) && true) && _) = _
  rw [← flags, Bool.and_true]; exact Bool.and_comm _ _

theorem mem_reportRelation_iff (p : Preexecution σ) (h : idsUnique p) (v : σ)
    (c : Candidate (ids p).length) (hp : c.checkPartition p = true) (display : Bool)
    (r : BaseRel) (a b : Vertex p) :
    (actionId p a, actionId p b) ∈ reportRelation p v c display r ↔
      (actionId p a, actionId p b) ∈ blockingRelation p v c display r ∧
        (c.event a).thread ≠ .initial ∧ (c.event b).thread ≠ .initial := by
  rw [reportRelation, mem_projectEdges_iff p h, Env.observe_iff, mem_blockingRelation_iff p h]
  simp [report_visible_eq p v c hp, and_assoc, and_left_comm, and_comm]

/-- Keeping carrier indices internally does not change the original visible
row filter or its traversal order. -/
theorem projectedActions_filter (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) : projectedActions p v c display =
      (vertices (ids p).length).filterMap (fun a =>
        let η := c.envForRC11 p v display
        if η.active a && η.visible a then
          match (c.event a).thread with
          | .initial => none
          | .ordinary t => some ⟨actionId p a, t, (c.event a).form⟩
        else none) := by
  simp only [projectedActions, projectedIndexedActions, List.map_filterMap]
  congr 1; funext a
  split <;> cases (c.event a).thread <;> rfl

theorem extract_inconsistent (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (report : Report (ids p).length)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report))
    (hc : report.consistent = false) : extract p v c display = .ok .inconsistent := by
  simp [extract, extractWith, hr, hc, Bind.bind, Except.bind] <;> rfl

theorem extract_inconsistent_iff (p : Preexecution σ) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (report : Report (ids p).length)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report)) :
    extract p v c display = .ok .inconsistent ↔ report.consistent = false := by
  unfold extract
  rw [hr]
  cases h : report.consistent
  · simp [extractWith, h, Bind.bind, Except.bind, Bool.not_false, Pure.pure, Except.pure]
  · simp [extractWith, h, Bind.bind, Except.bind, Bool.not_true, Bool.false_eq,
      Pure.pure, Except.pure]

theorem extract_execution_iff (p : Preexecution σ) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (report : Report (ids p).length)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report)) :
    (∃ view, extract p v c display = .ok (.execution view)) ↔
      report.consistent = true := by
  unfold extract
  rw [hr]
  cases h : report.consistent
  · simp [extractWith, h, Bind.bind, Except.bind, Bool.not_false, Pure.pure, Except.pure]
  · simp [extractWith, h, Bind.bind, Except.bind, Bool.not_true, Bool.false_eq,
      Pure.pure, Except.pure]

theorem extract_execution_raceFree (p : Preexecution σ) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (report : Report (ids p).length)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report)) (view : ExecutionView)
    (h : extract p v c display = .ok (.execution view)) :
    view.raceFree = report.raceFree := by
  cases hc : report.consistent with
  | false =>
    unfold extract at h
    rw [hr] at h
    simp [extractWith, hc, Bind.bind, Except.bind] at h
    cases h
  | true =>
    unfold extract at h
    rw [hr] at h
    simp [extractWith, hc, Bind.bind, Except.bind] at h
    cases h
    rfl

theorem extract_ub_iff (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (report : Report (ids p).length)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report)) :
    (∃ view, extract p v c display = .ok (.execution view) ∧ view.raceFree = false) ↔
      report.consistent = true ∧ report.raceFree = false := by
  constructor
  · rintro ⟨view, h, hfree⟩
    have hc : report.consistent = true := (extract_execution_iff p v c display report hr).mp ⟨view, h⟩
    exact ⟨hc, (extract_execution_raceFree p v c display report hr view h).symm ▸ hfree⟩
  · rintro ⟨hc, hfree⟩
    obtain ⟨view, h⟩ := (extract_execution_iff p v c display report hr).mpr hc
    exact ⟨view, h, (extract_execution_raceFree p v c display report hr view h).trans hfree⟩

theorem extract_derived_eq (p : Preexecution σ) (v : σ)
    (c : Candidate (ids p).length) (display : Bool) (report : Report (ids p).length)
    (hp : c.checkPartition p = true)
    (hw : BaseWitness.checkPreexec p v c.witness = true)
    (hc : report.consistent = true)
    (hr : ConcreteRC11.run p v c display = .ok (.checked report)) :
    ∃ view, extract p v c display = .ok (.execution view) ∧
      view.derived = [(.prim .addr, reportRelation p v c display .addr),
        (.prim .data, reportRelation p v c display .data)] := by
  have hrun := run_of_checks p v c display hp hw
  have hcat : RC11.program.run (c.envForRC11 p v display) = .ok report := by
    rw [hrun] at hr
    cases h : RC11.program.run (c.envForRC11 p v display) with
    | error e =>
      simp only [h] at hr
      cases hr
    | ok r' =>
      simp only [h] at hr
      cases hr
      rfl
  have hout := RC11.run_outputs (c.envForRC11 p v display) report hcat
  let view : ExecutionView :=
    { blocking := footprint p v c display
      preexec := ⟨projectedActions p v c display,
        (projectedActions p v c display).map ActionView.thread |>.eraseDups,
        reportRelation p v c display .po, reportRelation p v c display .asw⟩
      witness := ⟨reportRelation p v c display .rf,
        reportRelation p v c display .co, []⟩
      derived := [(.prim .addr, reportRelation p v c display .addr),
        (.prim .data, reportRelation p v c display .data)]
      ub := report.ub.map fun (name, es) => (name, projectEdges p es)
      raceFree := report.raceFree }
  refine ⟨view, ?_, ?_⟩
  · simp [view, extract, extractWith, hr, hc, Bind.bind, Except.bind, Pure.pure,
      Except.pure, hout, reportRelation]
  · rfl

end Silmaril.Cerberus.Bmc.GenericExtraction
