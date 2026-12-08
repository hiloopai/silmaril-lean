module

public import Silmaril.Proofs.Machine.BNIL.Live
public import Silmaril.Proofs.Machine.BNIL.Expr

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

variable {c : Config} {a : Site} {inv : Invocation} {f : Frame} {b : Block}
    {vars : Array (Option UInt64)} {stack : Stack} {s : State} {h : Heap} {rets : List UInt64}
    {dst target : Nat} {args : List Expr}

/-- Evaluate every argument in the caller's locals before committing the new
    activation. The same lemma applies to a pushed or inherited continuation. -/
private theorem progress_enter {child : Site} {label : String} (ok : Checked c)
    (ctx : Context c a inv f s h rets) (size : f.vars.size = (a.fn c).locals)
    (wf : CallWF c.p (a.fn c) child.id args) (covered : Covered c child)
    (index : child.inv = a.inv) (saved : Saved c a.inv h child.base child.ret stack)
    (mem : ∀ item ∈ (callAction c a.base child args).blocks label, item ∈ graph c) :
    Progress c a.inv rets label h (do
      let values ← args.mapM (eval f.vars)
      let entered ← entry c.p child.id values
      return .next entered stack s) := by
  have small := ok.small
  have fits := ctx.fits
  have bound : a.base + 2 * f.vars.size ≤ 2^64 := by omega
  obtain ⟨⟨callee, lookup, arity⟩, valid⟩ := wf
  rw [covered.lookup] at lookup
  cases lookup
  rw [← size] at valid
  have test := argsDefined_eval ctx.locals bound args valid
  cases argsResult : args.mapM (eval f.vars) with
  | error msg =>
    rw [argsResult] at test
    change (argsDefined a.base args).eval h = .ok 0 at test
    refine ⟨args_error_ne_fuel argsResult, (action_reaches mem ?_).mono (by change 2 ≤ 5; decide)⟩
    simp [act, callAction, guardsEval, test, bind, Except.bind, pure, Except.pure]
  | ok words =>
    rw [argsResult] at test
    change (argsDefined a.base args).eval h = .ok 1 at test
    have argValues := args_eval ctx.locals bound args valid argsResult
    have fn := functionWF ok.program covered.lookup
    obtain ⟨first, entryAt, found, empty⟩ := fn.first
    obtain ⟨locals, out, entered, sized, writes, loc, same⟩ :=
      enter_sound (by omega) covered.bounded fn.params (arity.trans (args_length argsResult))
        argValues covered.lookup entryAt
    simp only [bind, Except.bind, entered, pure, Except.pure, Progress]
    refine ⟨child, first, locals, out, index, ?_, ?_, ?_⟩
    · refine ⟨covered, Ready.entry entryAt found empty sized, loc, ?_⟩
      rw [index]
      exact saved.move (Nat.le_refl _) (fun j _ below => same j (.inl below))
    · have len := ctx.length
      have installed := (List.getElem?_eq_some_iff.mp ctx.installed).choose
      have lo := covered.lo
      exact ctx.world.congr (by omega) (fun j hj => same j (.inl (by omega)))
    · refine (action_reaches mem ?_).mono (by change 2 ≤ 5; decide)
      simp [act, callAction, guardsEval, test, writes, bind, Except.bind, pure, Except.pure,
        Site.first, entryAt]

/-- A normal call saves the next statement index and the destination slot in
    the caller. The callee's local writes are entirely above that slice. -/
theorem progress_call (ok : Checked c) (live : Live c a f b vars stack h)
    (ctx : Context c a inv {f with vars} s h rets)
    (get : b.body[f.index]? = some (.call dst target args))
    (wf : StmtWF c.p (a.fn c) (.call dst target args)) :
    Progress c a.inv rets (a.point f.pc f.index) h
      (stepStmt c.p c.layout inv.tag {f with vars} stack s (.call dst target args)) := by
  let next := {f with index := f.index + 1, vars}
  let child := a.call c f.pc f.index dst target
  have size := live.ready.size.trans (congrArg Function.locals live.ready.fn)
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  obtain ⟨bound, valid⟩ := wf
  have saved : Saved c a.inv h child.base child.ret ((next, dst) :: stack) := by
    refine Saved.caller (f := next) live.cov rfl (live.ready.next lt rfl)
      (Nat.zero_lt_succ _) ?_ live.loc ?_ live.saved
    · exact size.symm ▸ bound
    · change a.base + 2 * vars.size ≤ a.base + 2 * (a.fn c).locals
      exact Nat.le_of_eq (by rw [size])
  refine progress_enter (child := child) ok ctx size valid ?_ rfl saved ?_
  · unfold child
    rw [live.ready.pc]
    exact live.cov.call ok.sites live.ready.mem get
  · unfold child
    rw [live.ready.pc]
    exact stmt_mem live.cov live.ready.mem get

/-- Tail transfer retains the saved stack and its return destination. The
    callee may be several static slices above the last suspended caller. -/
theorem progress_tail (ok : Checked c) (live : Live c a f b vars stack h)
    (ctx : Context c a inv {f with vars} s h rets)
    (ix : f.index = b.body.length) (get : b.term = .tailCall target args)
    (wf : TermWF c.p (a.fn c) (.tailCall target args)) :
    Progress c a.inv rets (a.point f.pc f.index) h
      (stepTerm c.p {f with vars} stack s (.tailCall target args)) := by
  have size := live.ready.size.trans (congrArg Function.locals live.ready.fn)
  have covered := live.cov.tail ok.sites live.ready.mem get
  refine progress_enter (child := a.tail c b.label target) (args := args)
    ok ctx size wf covered rfl ?_ ?_
  · exact live.saved.move (Nat.le_add_right _ _) (fun _ _ _ => rfl)
  · rw [live.ready.pc, ix]
    have mem := term_mem live.cov live.ready.mem
    simp only [termGraph, get] at mem
    exact mem

end Silmaril.Proofs.Machine.BNIL.Simulation
