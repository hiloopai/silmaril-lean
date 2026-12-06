module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Correctness
import Silmaril.Cerberus.Bmc.Cat.RC11.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch

open Silmaril.Cerberus.Bmc Cat Preexec
open Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch

private theorem taken_po (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows) :
    let η := (s.fixed thread v).env w
    let arm : Fin Rows := if s.body.taken v then 3 else 4
    η.rel .po 1 arm = true ∧ η.rel .po 2 arm = true ∧ η.rel .po arm 5 = true := by
  have edges : s.preexec.po =
      [(s.global.aid .store, s.body.result.id), (s.global.aid .store, s.body.no.id),
       (s.global.aid .store, s.body.yes.id), (s.global.aid .store, s.body.guard.id),
       (s.body.no.id, s.body.result.id), (s.body.yes.id, s.body.result.id),
       (s.body.guard.id, s.body.result.id), (s.body.guard.id, s.body.no.id),
       (s.body.guard.id, s.body.yes.id)] := rfl
  dsimp only
  cases h : s.body.taken v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor
  · change rawB s.preexec.po (s.global.aid .store) s.body.no.id = true
    simp [edges, rawB]
  · change rawB s.preexec.po s.body.guard.id s.body.no.id = true ∧
      rawB s.preexec.po s.body.no.id s.body.result.id = true
    simp [edges, rawB]
  · change rawB s.preexec.po (s.global.aid .store) s.body.yes.id = true
    simp [edges, rawB]
  · change rawB s.preexec.po s.body.guard.id s.body.yes.id = true ∧
      rawB s.preexec.po s.body.yes.id s.body.result.id = true
    simp [edges, rawB]

/-- Every accepted bounded witness has the sequential RF sources. The statement
constrains the given witness, not an independently reconstructed one. -/
theorem acceptedReads (s : Shape) (thread : ThreadId) (v : ReadValues) (w : WitnessSmt.Choices Rows)
    (ok : s.Bounded thread v w) : w.rf ReadSite.guard.index = 1 ∧
      w.rf ReadSite.result.index = if s.body.taken v then 3 else 4 := by
  let fixed := s.fixed thread v
  let η := fixed.env w
  let arm : Fin Rows := if s.body.taken v then 3 else 4
  have casesArm (src : Fin Rows)
      (h : src = 1 ∨ (src = 3 ∧ s.body.taken v = true) ∨ (src = 4 ∧ s.body.taken v = false)) :
      src = 1 ∨ src = arm := by
    rcases h with hp | ⟨ht,h⟩ | ⟨hf,h⟩
    · exact .inl hp
    · exact .inr (by simpa [arm,h] using ht)
    · exact .inr (by simpa [arm,h] using hf)
  have aa : η.active arm = true := by
    change (s.fixed thread v).active arm = true
    rw [alternate_activity]
    cases h : s.body.taken v <;> simp [arm,h,Row.ofIndex,Rows]
  have ap : η.active 1 = true := alternate_activity s thread v 1
  have ag : η.active 2 = true := alternate_activity s thread v 2
  have ar : η.active 5 = true := alternate_activity s thread v 5
  have wk : (fixed.kind arm).isWrite = true := by
    cases h : s.body.taken v <;> simp [arm,h] <;> rfl
  have wtag : η.set .w arm = true := by
    cases h : s.body.taken v <;> simp [arm,h] <;> rfl
  have apart : (1 : Fin Rows) ≠ arm := by cases h : s.body.taken v <;> simp [arm,h]
  have apartR : (5 : Fin Rows) ≠ arm := by cases h : s.body.taken v <;> simp [arm,h]
  obtain ⟨p_a,g_a,a_r⟩ := taken_po s thread v w
  obtain ⟨bs,check,all⟩ := ok.2
  have rules := RC11.readChecks η check all
  have first := casesArm _ (read_from s thread v w ok .guard).2.1
  have last := casesArm _ (read_from s thread v w ok .result).2.1
  have guardRF : w.rf ReadSite.guard.index = 1 := by
    rcases first with h | h
    · exact h
    · have rf : η.rel .rf arm 2 = true :=
        (BaseWitness.rf_iff (fixed.witness w) arm 2).mpr ⟨rfl,h⟩
      exact False.elim (rules.noFutureRf ag aa g_a rf)
  have witnesses := (BaseWitness.check_iff (fixed.witness w) fixed.active fixed.initial).mp ok.1
  have clockNe : w.clock 1 ≠ w.clock arm := witnesses.2.1 1 arm ⟨rfl,wk,ap,aa,apart,rfl⟩
  have clockOrder : w.clock 1 < w.clock arm := by
    by_contra notForward
    have backward : w.clock arm < w.clock 1 := by omega
    have co : η.rel .co arm 1 = true :=
      (BaseWitness.co_iff (fixed.witness w) arm 1).mpr ⟨backward,wk,rfl,rfl⟩
    exact rules.noBackwardCo ap aa rfl wtag p_a co
  have armRF : w.rf ReadSite.result.index = arm := by
    rcases last with h | h
    · have rf : η.rel .rf 1 5 = true := (BaseWitness.rf_iff (fixed.witness w) 1 5).mpr ⟨rfl,h⟩
      have co : η.rel .co 1 arm = true := (BaseWitness.co_iff (fixed.witness w) 1 arm).mpr ⟨clockOrder,rfl,wk,rfl⟩
      exact False.elim (rules.noStaleRf ap aa ar rfl wtag rfl a_r rf co apartR)
    · exact h
  exact ⟨guardRF, armRF⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch
