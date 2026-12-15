module

public import Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AxiomaticBridge.Execution

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge.Proofs

open Silmaril.X86.MemoryModel
open Silmaril.Isotope.LambdaSSA.Semantics
open V2.X86 Tso BlockBridge

variable {es : Word} {p : List Word} {q : Nat → Cursor} {v : Nat → Val}
    {m u : Mem}

private def byteEvent (t : Nat) (e : XEvent Nat) : Prop :=
  e.thread = t ∧ match e with
    | .load _ _ bs | .store _ _ bs => bs.length = 1
    | .fence _ => True
    | .rmw .. => False

private theorem instr_byte {t : Nat} {op : MemOp x86Config} {a b : Val} {tail : Word}
    (h : instr t op a es b tail) (ht : ∀ e ∈ tail, byteEvent t e) :
    ∀ e ∈ es, byteEvent t e := by
  obtain ⟨c, r, e, call, obs, rfl⟩ := h
  have head : byteEvent t e := by
    cases call <;> cases obs <;>
      simp [byteEvent, XEvent.thread, Bridge.dataToBytes, Bridge.readResultToBytes]
  exact List.forall_mem_cons.mpr ⟨head, ht⟩

private theorem eval_byte {t : Nat} {env : Env Silmaril.Sail.BitVec.Atom}
    {term : Silmaril.Isotope.LambdaSSA.Tm (MemOp x86Config)} {a : Val} {tail : Word}
    (h : Tm.Eval (instr t) env term es a tail) :
    (∀ e ∈ tail, byteEvent t e) → ∀ e ∈ es, byteEvent t e := by
  induction h with
  | var | unit => exact id
  | op _ hi ih => exact fun h => ih (instr_byte hi h)
  | inl _ ih | inr _ ih => exact ih
  | let₁ _ _ lhs rhs | pair _ _ lhs rhs | let₂ _ _ lhs rhs
  | case_inl _ _ lhs rhs | case_inr _ _ lhs rhs => exact fun h => lhs (rhs h)

private theorem byte_foot {t : Nat} {e : XEvent Nat} {f : Nat × Nat}
    (h : byteEvent t e) (hf : f ∈ OpAx.footOf e) : f.2 = 1 := by
  cases e <;> simp_all [byteEvent, OpAx.footOf]

theorem block_shape (h : localEval q p v) :
    OpAx.ThreadsOk p ∧ OpAx.ThreadCells p ∧ OpAx.RmwSized p := by
  have good (t : Nat) (row : Word) (hr : p[t]? = some row) : ∀ e ∈ row, byteEvent t e := by
    have ev := h t
    rw [hr] at ev
    exact eval_byte ev (by simp)
  refine ⟨fun t row hr e he => (good t row hr e he).1, ?_, ?_⟩
  · intro t row hr e he e' he' f hf g hg ov
    have h₁ := byte_foot (good t row hr e he) hf
    have h₂ := byte_foot (good t row hr e' he') hg
    obtain ⟨x, _⟩ := ov
    exact Prod.ext (by omega) (by omega)
  · intro t row hr e he _ _ _ _ eq
    subst e
    exact (good t row hr _ he).2.elim

theorem evaluates_iff (proj : Projects es p) : evaluates q es v ↔ localEval q p v := by
  unfold evaluates localEval
  exact forall_congr' fun t => by rw [← proj]; rfl

theorem blocks_iff (q : Nat → Cursor) (v : Nat → Val) (p : List Word)
    (m u : Mem) (covered : OpAx.InitCovers p m) :
    (∃ es q', Projects es p ∧ Visible.Runs (program.run Control.tso XFlush)
      (q, xembed m) es (q', xembed u) ∧ finished q' v) ↔
    localEval q p v ∧ ∃ x, OpAx.Explains Axiomatic.Exec.Tso p m (xembed u) x ∧
      OpAx.RmwPaired x := by
  constructor
  · rintro ⟨es, q', proj, h, done⟩
    obtain ⟨ev, run⟩ := (BlockBridge.tso_iff ..).mp ⟨q', h, done⟩
    have hv := (evaluates_iff proj).mp ev
    obtain ⟨ht, hc, _⟩ := block_shape hv
    exact ⟨hv, OpAx.run_explains_tso_paired ht hc (run_of_execution run proj)⟩
  · rintro ⟨hv, x, hx, paired⟩
    obtain ⟨ht, _, hs⟩ := block_shape hv
    have run := OpAx.ax_explains_run ht hs covered (s := xembed u) (fun _ => rfl) paired hx
    obtain ⟨es, a, proj, mem, flushes⟩ := extract_run ht run
    obtain ⟨q', ctrl, done⟩ := (schedule_iff ..).mpr ((evaluates_iff proj).mpr hv)
    exact ⟨es, q', proj, (Visible.tso_iff ..).mpr ⟨ctrl, a, mem, flushes⟩, done⟩

private theorem sb_replay (t : Nat) (b : Bool) :
    replay (SB.start b) t
      [.store t (SB.addr b).toNat [1], .load t (SB.addr (!b)).toNat [0]] (SB.zeros false) := by
  apply Tm.Eval.let₁ (.op (.pair .var .var)
    ((store_iff t (SB.addr b) 1 ..).mpr ⟨rfl, rfl⟩))
  exact .let₁ (.op .var ((load_iff t (SB.addr (!b)) ..).mpr ⟨0, rfl, rfl⟩)) .var

theorem sb_separates :
    ∃ es u q', Projects es OpAx.sbP ∧ Visible.Runs (program.run Control.tso XFlush)
      (sb, xembed Tso.Litmus.zeroMem) es (q', xembed u) ∧
      finished q' (fun _ => SB.zeros false) ∧
      ∀ x, ¬ OpAx.Explains Axiomatic.Exec.Sc OpAx.sbP Tso.Litmus.zeroMem (xembed u) x := by
  have ev : localEval sb OpAx.sbP (fun _ => SB.zeros false) := by
    rintro (_ | _ | t)
    · exact sb_replay 0 false
    · exact sb_replay 1 true
    · exact .var
  obtain ⟨s, run, bad⟩ := OpAx.sb_weak_not_sc
  obtain ⟨ht, hc, _⟩ := block_shape ev
  have eq : s = xembed s.memory := by
    obtain ⟨heap, buf⟩ := s
    exact congrArg (XState.mk heap) (funext run.2)
  have cand := OpAx.run_explains_tso_paired ht hc run
  rw [eq] at cand bad
  obtain ⟨es, q', proj, h, done⟩ :=
    (blocks_iff _ _ _ _ _ OpAx.sb_initCovers).mpr ⟨ev, cand⟩
  exact ⟨es, _, q', proj, h, done, bad⟩

end Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge.Proofs
