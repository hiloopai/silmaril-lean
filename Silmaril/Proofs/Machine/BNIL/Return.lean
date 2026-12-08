module

public import Silmaril.Proofs.Machine.BNIL.Live
public import Silmaril.Proofs.Machine.BNIL.Save

public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

/-- A return either completes an invocation or restores its suspended caller.
    Evaluation failure leaves both the result area and the caller untouched. -/
theorem progress_ret {c : Config} {a : Site} {f : Frame} {b : Block}
    {vars : Array (Option UInt64)} {stack : Stack} {s : State} {h : Heap}
    {inv : Invocation} {rets : List UInt64} {e : Expr}
    (ok : Checked c) (live : Live c a f b vars stack h)
    (ctx : Context c a inv {f with vars} s h rets)
    (ix : f.index = b.body.length) (get : b.term = .ret e) (wf : TermWF c.p (a.fn c) (.ret e)) :
    Progress c a.inv rets (a.point f.pc f.index) h (stepTerm c.p {f with vars} stack s (.ret e)) := by
  let action : Action := ⟨[defined a.base e], a.ret.save (word a.base e), a.ret.dest⟩
  have member : ∀ item ∈ action.blocks (a.point f.pc f.index), item ∈ graph c := by
    simpa only [action, Action.blocks, termGraph, get, live.ready.pc, ix] using
      term_mem live.cov live.ready.mem
  have size := live.ready.size.trans (congrArg Function.locals live.ready.fn)
  have check : e.validate vars.size = .ok () := by rw [size]; exact wf
  have small := ok.small
  have fits := live.cov.bounded
  have bound : a.base + 2 * vars.size ≤ 2^64 := by omega
  have flag := defined_eval live.loc bound e check
  cases result : eval vars e with
  | error msg =>
    rw [result] at flag
    change (defined a.base e).eval h = .ok 0 at flag
    simp only [stepTerm, result, bind, Except.bind, Progress]
    exact ⟨eval_error_ne_fuel result, (action_reaches member
      (by simp [act, action, guardsEval, flag, bind, Except.bind, pure, Except.pure])).mono (by change 2 ≤ 5; decide)⟩
  | ok x =>
    rw [result] at flag
    change (defined a.base e).eval h = .ok 1 at flag
    have value := word_eval live.loc bound e check result
    have installed := (List.getElem?_eq_some_iff.mp ctx.installed).choose
    have saved := live.saved
    generalize ret : a.ret = r at saved
    cases saved with
    | outer =>
      obtain ⟨out, writes, world⟩ := saveOuter ctx.world ctx.length installed small value
      simp only [stepTerm, result, bind, Except.bind, pure, Except.pure, Progress]
      refine ⟨out, world, (action_reaches member ?_).mono (by change 2 ≤ 5; decide)⟩
      simp [act, action, ret, ReturnTo.dest, guardsEval, flag, writes, bind, Except.bind,
        pure, Except.pure]
    | @caller _ caller frame block dst rest cov index ready positive slot loc below tail =>
      obtain ⟨out, writes, locals, same⟩ :=
        setLocal_sound (size := c.size) (by omega) (by omega) loc slot value
      simp only [stepTerm, result, bind, Except.bind, pure, Except.pure, Progress]
      let updated := frame.vars.set! dst (some x)
      refine ⟨caller, block, updated, out, index, ⟨cov, ?_, locals, ?_⟩, ?_, (action_reaches member ?_).mono (by change 2 ≤ 5; decide)⟩
      · refine ⟨ready.fn, ready.found, ready.pc, ready.index, ?_, ?_⟩
        · exact (Array.size_set! ..).trans ready.size
        · simp [show frame.index ≠ 0 from Nat.ne_of_gt positive, updated]
      · rw [index]
        exact tail.move (Nat.le_refl _) (fun j _ hj => same j (.inl hj))
      · have length := ctx.length
        exact ctx.world.congr (by omega) (fun j hj =>
          same j (.inl (Nat.lt_of_lt_of_le hj cov.lo)))
      · simp [act, action, ret, ReturnTo.dest, ReturnTo.save, guardsEval, flag, writes,
          bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Machine.BNIL.Simulation
