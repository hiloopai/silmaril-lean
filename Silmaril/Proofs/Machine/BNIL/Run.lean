module

public import Silmaril.Proofs.Machine.BNIL.Step
public import Silmaril.Proofs.Machine.BNIL.Start

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation
open Silmaril.Machine.BNIL VeIR.Plan

variable {c : Config} {a : Site} {f : Frame} {b : Block} {vars : Array (Option UInt64)}
  {stack : Stack} {h : Heap} {s : State} {inv : Invocation} {rets : List UInt64}
  {fuel : Nat} {x : UInt64} {after : State} {msg : String}

/-- Success needs only enough capacity for the final source trace. Prefix
    monotonicity supplies the bound at each memory operation. -/
theorem sourceRun_ok (ok : Checked c) (live : Live c a f b vars stack h)
    (get : c.calls[a.inv]? = some inv) (world : World c h s rets) (len : rets.length = a.inv)
    (ran : sourceRun c.p c.layout inv.tag fuel f stack s = .ok (x, after))
    (room : after.trace.size ≤ c.capacity) :
    ∃ out, World c out after (rets ++ [x]) ∧
      Reaches c (a.point f.pc f.index) h (invokeLabel (a.inv+1)) out (5 * fuel) := by
  induction fuel generalizing a f b vars stack h s with
  | zero => contradiction
  | succ fuel ih =>
    rw [sourceRun] at ran
    cases step : sourceStep c.p c.layout inv.tag f stack s with
    | error e => rw [step] at ran; contradiction
    | ok st =>
      rw [step] at ran
      cases st with
      | done v state =>
        cases ran
        have pr := progress ok live get world len (by intro _ _ _ eq; rw [step] at eq; cases eq)
        rw [step] at pr
        obtain ⟨out, result, path⟩ := pr
        exact ⟨out, result, path.mono (by omega)⟩
      | next next rest state =>
        change sourceRun c.p c.layout inv.tag fuel next rest state = .ok (x, after) at ran
        have bound := Nat.le_trans (sourceRun_trace ran).mono room
        have pr := progress ok live get world len (by
          intro _ _ _ eq
          rw [step] at eq
          cases eq
          exact bound)
        rw [step, Progress] at pr
        obtain ⟨a', b', vars', mid, index, live', world', prefixPath⟩ := pr
        obtain ⟨out, result, suffixPath⟩ := ih live' (by rw [index]; exact get) world'
          (len.trans index.symm) ran
        rw [index] at suffixPath
        exact ⟨out, result, (prefixPath.trans suffixPath).mono (by omega)⟩

/-- The source discards its trace on error. Charge at most one event per
    remaining source step, so capacity cannot cause the simulated trap. -/
theorem sourceRun_trap (ok : Checked c) (live : Live c a f b vars stack h)
    (get : c.calls[a.inv]? = some inv) (world : World c h s rets) (len : rets.length = a.inv)
    (ran : sourceRun c.p c.layout inv.tag fuel f stack s = .error msg)
    (semantic : msg ≠ "instruction budget exhausted")
    (room : s.trace.size + fuel ≤ c.capacity) :
    ∃ out, Reaches c (a.point f.pc f.index) h "trap" out (5 * fuel) := by
  induction fuel generalizing a f b vars stack h s with
  | zero => cases ran; exact False.elim (semantic rfl)
  | succ fuel ih =>
    rw [sourceRun] at ran
    have pr := progress ok live get world len (by
      intro _ _ after eq
      have growth := (sourceStep_trace eq).bounded
      change after.trace.size ≤ s.trace.size + 1 at growth
      omega)
    cases step : sourceStep c.p c.layout inv.tag f stack s with
    | error e =>
      rw [step, Progress] at pr
      exact ⟨h, pr.2.mono (by omega)⟩
    | ok st =>
      rw [step] at ran pr
      cases st with
      | done => contradiction
      | next next rest state =>
        have growth := (sourceStep_trace step).bounded
        change state.trace.size ≤ s.trace.size + 1 at growth
        rw [Progress] at pr
        obtain ⟨a', b', vars', mid, index, live', world', prefixPath⟩ := pr
        obtain ⟨out, suffixPath⟩ := ih live' (by rw [index]; exact get) world'
          (len.trans index.symm) ran (by omega)
        exact ⟨out, (prefixPath.trans suffixPath).mono (by omega)⟩

end Silmaril.Proofs.Machine.BNIL.Simulation
