module

public import Silmaril.Proofs.Machine.BNIL.Branch
public import Silmaril.Proofs.Machine.BNIL.Call
public import Silmaril.Proofs.Machine.BNIL.Load
public import Silmaril.Proofs.Machine.BNIL.Return
public import Silmaril.Proofs.Machine.BNIL.Store

public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

variable {c : Config} {a : Site} {f : Frame} {b : Block} {vars : Array (Option UInt64)}
  {stack : Stack} {h : Heap} {inv : Invocation} {s : State} {rets : List UInt64}

private theorem progress_basic {stmt : Stmt} (live : Live c a f b vars stack h)
    (get : b.body[f.index]? = some stmt)
    (basic : Basic c a inv {f with vars} stack s h rets stmt) :
    Progress c a.inv rets (a.point f.pc f.index) h
      (stepStmt c.p c.layout inv.tag {f with vars} stack s stmt) := by
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rcases basic with ⟨msg, err, semantic, failed⟩ |
    ⟨updated, state, out, step, commit, size, locals, world, keeps⟩
  · rw [err]
    refine ⟨semantic, ?_⟩
    simp only [live.ready.pc] at failed ⊢
    exact stmt_reaches live.cov live.ready.mem get failed
  · rw [step]
    refine ⟨a, b, updated, out, rfl,
      ⟨live.cov, live.ready.next lt size, locals, live.saved.move (Nat.le_refl _) keeps⟩,
      world, ?_⟩
    simp only [live.ready.pc] at commit ⊢
    exact stmt_reaches live.cov live.ready.mem get commit

private theorem progress_branch (live : Live c a f b vars stack h) (world : World c h s rets)
    (length : rets.length ≤ c.calls.length) (branch : Branches c a f b vars stack s h) :
    Progress c a.inv rets (a.point f.pc f.index) h (stepTerm c.p {f with vars} stack s b.term) := by
  rcases branch with ⟨msg, err, semantic, failed⟩ |
    ⟨next, block, updated, out, step, ready, locals, same, reach⟩
  · rw [err]
    exact ⟨semantic, failed⟩
  · rw [step]
    exact ⟨a, block, updated, out, rfl,
      ⟨live.cov, ready, locals, live.saved.move (Nat.le_refl _) (fun j _ hj => same j (.inl hj))⟩,
      world.congr length (fun j hj => same j (.inl (Nat.lt_of_lt_of_le hj live.cov.lo))), reach⟩

/-- Each source iteration is simulated by a finite prefix of the generated
    graph. A trace slot is needed only if this iteration records an event. -/
theorem progress (ok : Checked c) (live : Live c a f b vars stack h)
    (get : c.calls[a.inv]? = some inv) (world : World c h s rets) (len : rets.length = a.inv)
    (room : ∀ next rest after, sourceStep c.p c.layout inv.tag f stack s = .ok (.next next rest after) →
      after.trace.size ≤ c.capacity) :
    Progress c a.inv rets (a.point f.pc f.index) h (sourceStep c.p c.layout inv.tag f stack s) := by
  have wf := (functionWF ok.program live.cov.lookup).blocks b live.ready.mem
  have size := live.ready.size.trans (congrArg Function.locals live.ready.fn)
  have ctx : Context c a inv {f with vars} s h rets :=
    ⟨ok.small, ok.valid, ok.calls, get, live.cov.lo, by simp only [size]; exact live.cov.bounded,
      live.loc, world, len⟩
  rw [live.ready.step] at room ⊢
  cases found : b.body[f.index]? with
  | some stmt =>
    simp only [found] at room
    have valid := wf.stmts stmt (List.mem_of_getElem? found)
    cases stmt with
    | call => exact progress_call ok live ctx found valid
    | assign =>
      obtain ⟨dst, expr⟩ := valid
      exact progress_basic live found
        (basic_assign ctx (by simp only [size]; exact dst) (by simp only [size]; exact expr))
    | load =>
      obtain ⟨dst, pos, width, addr, _⟩ := valid
      exact progress_basic live found
        (basic_load ctx (by simp only [size]; exact dst) pos width (by simp only [size]; exact addr) room)
    | store =>
      obtain ⟨pos, width, addr, _, value, _⟩ := valid
      exact progress_basic live found (basic_store ctx pos width
        (by simp only [size]; exact addr) (by simp only [size]; exact value) room)
  | none =>
    have ix := Nat.le_antisymm live.ready.index (List.getElem?_eq_none_iff.mp found)
    have length : rets.length ≤ c.calls.length := by
      rw [len]
      exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp get).choose
    have branch (kind : match b.term with | .br _ | .condBr .. | .trap => True | _ => False) :=
      progress_branch live world length (branches_sound ok.small live.cov live.ready live.loc ix wf kind)
    have term := wf.term
    dsimp only
    cases getTerm : b.term with
    | ret e => rw [getTerm] at term; exact progress_ret ok live ctx ix getTerm term
    | tailCall => rw [getTerm] at term; exact progress_tail ok live ctx ix getTerm term
    | br | condBr | trap => rw [← getTerm]; exact branch (by rw [getTerm]; trivial)

end Silmaril.Proofs.Machine.BNIL.Simulation
