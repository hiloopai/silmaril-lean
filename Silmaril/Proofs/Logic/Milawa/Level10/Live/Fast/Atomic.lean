module

public import Silmaril.Logic.Milawa.Level10.Live.Fast.Atomic.Defs

public section

namespace Silmaril.Milawa.Level10.Live.Fast.Atomic.Proofs

open ClauseRewrite.Live (Assumptions Cache Control Eqset crewrite failTrace tryGround noexec)
open Level8 (Hypbox StepEvidence Trace)
open Level8.EqTrace (Tree)

private theorem findSpoke (tail : List Tree) (term head : Term)
    (wellFormed : tail.all (fun spoke => spoke.ends.lhs == head) = true) :
    (if (tail.map (·.ends.rhs)).contains term then some head else none) =
      (tail.find? (fun spoke => spoke.ends.rhs == term)).map (·.ends.lhs) := by
  induction tail with
  | nil => rfl
  | cons spoke rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at wellFormed
    by_cases hit : spoke.ends.rhs = term
    · simp [hit, eq_of_beq wellFormed.1]
    · simpa [hit, Ne.symm hit] using ih wellFormed.2

theorem lookup_ofSlow (rows : List Eqset) (term : Term) (wellFormed : rows.all coherent = true) :
    lookup (rows.map FastEqset.ofSlow) term =
      (rows.findSome? (·.lookup term)).map (·.ends.lhs) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at wellFormed
    have head : (FastEqset.ofSlow row).lookup term = (row.lookup term).map (·.ends.lhs) := by
      unfold FastEqset.lookup Eqset.lookup FastEqset.ofSlow
      split
      · rfl
      · exact findSpoke row.tail term row.head wellFormed.1
    simp only [lookup, List.map_cons, List.findSome?_cons] at ih ⊢
    rw [head, ih wellFormed.2]
    cases row.lookup term <;> rfl

private theorem rewrite_image (ctrl : Control) (assms : Assumptions) (term : Term)
    (iffp : Bool) (cache : Cache) (step : Step)
    (computed : rewrite ctrl assms term iffp = some step) :
    (crewrite ctrl assms ctrl.world.rlimit ctrl.world.blimit [] term iffp cache).map
      (fun result => Step.ofEvidence (.rewrite result.value)) = some step := by
  cases term with
  | var name =>
    let term := Term.var name
    let rows := if iffp then assms.database.iffsets else assms.database.equalsets
    change (if rows.all coherent then some (.rewrite ((lookup (rows.map FastEqset.ofSlow) term).getD term) [])
      else none) = some step at computed
    split at computed
    · rename_i coherentRows
      rw [lookup_ofSlow rows term coherentRows] at computed
      let rowLookup : Option Term := Option.map (·.ends.lhs) (assms.database.tryEquiv term iffp)
      change some (.rewrite (rowLookup.getD term) []) = some step at computed
      rw [crewrite.eq_def, ← computed]
      unfold Assumptions.trace
      cases found : assms.database.tryEquiv term iffp <;>
        simp [rowLookup, term, found, Step.ofEvidence, failTrace, Trace.header, Trace.forced]
    · cases computed
  | quote value =>
    rw [← computed, crewrite.eq_def]
    cases iffp
    · by_cases zero : ctrl.world.depth = 0 <;>
        simp [rewrite, zero, Level8.Ground.resultTerm, Step.ofEvidence, failTrace, Trace.header, Trace.forced]
    · by_cases zero : ctrl.world.depth = 0
      · simp [rewrite, tryGround, zero, Step.ofEvidence, failTrace, Trace.header, Trace.forced]
      · by_cases same : Level8.Ground.resultTerm true value = .quote value
        · simp [rewrite, tryGround, zero, noexec, same, Step.ofEvidence, failTrace, Trace.header, Trace.forced]
        · simp [rewrite, tryGround, zero, noexec, same, Step.ofEvidence, Trace.header, Trace.forced]
  | call name args => cases computed
  | lambda formals body args => cases computed

theorem takeStep_image {ctrl : Control} {term : Term} {box : Hypbox} {step : Step}
    (computed : takeStep ctrl term box = some step) :
    (Live.takeEvidence ctrl term box).map Step.ofEvidence = some step := by
  unfold takeStep at computed
  unfold Live.takeEvidence
  cases boxEq : Assumptions.fromBox ctrl.world box with
  | none => simp [boxEq] at computed
  | some assms =>
    cases contradiction : assms.database.contradiction with
    | some trace => simpa [boxEq, contradiction, Step.ofEvidence] using computed
    | none =>
      have rewritten : rewrite ctrl assms term true = some step := by
        simpa [boxEq, contradiction] using computed
      have image := rewrite_image ctrl assms term true {} step rewritten
      cases result : crewrite ctrl assms ctrl.world.rlimit ctrl.world.blimit [] term true {} with
      | none => simp [result] at image
      | some rewritten => simpa [boxEq, contradiction, result] using image

theorem sweep_eq {ctrl : Control} {todo done : List Term} {forces : List Formula}
    {summary : Summary} (computed : Atomic.sweep ctrl todo done forces = some summary) :
    Fast.sweep ctrl todo done forces = some summary := by
  induction todo generalizing done forces with
  | nil => exact computed
  | cons term todo ih =>
    rw [Atomic.sweep] at computed
    rw [Fast.sweep]
    cases stepEq : takeStep ctrl term ⟨todo, done⟩ with
    | none => simp [stepEq] at computed
    | some step =>
      have image := takeStep_image stepEq
      cases evidenceEq : Live.takeEvidence ctrl term ⟨todo, done⟩ with
      | none => simp [evidenceEq] at image
      | some evidence =>
        have stepImage : Step.ofEvidence evidence = step := by simpa [evidenceEq] using image
        subst step
        cases evidence with
        | contradiction trace =>
          simpa [stepEq, evidenceEq, Step.ofEvidence] using computed
        | rewrite trace =>
          change (if Level8.obvious trace.header.rhs then some ⟨true, [], trace.forced ++ forces⟩
            else Fast.sweep ctrl todo (trace.header.rhs :: done) (trace.forced ++ forces)) = some summary
          by_cases proved : Level8.obvious trace.header.rhs
          · simpa [stepEq, Step.ofEvidence, proved] using computed
          · rw [ite_eq_right proved]
            apply ih
            simpa [stepEq, Step.ofEvidence, proved] using computed

end Silmaril.Milawa.Level10.Live.Fast.Atomic.Proofs
