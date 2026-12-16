module

public import Silmaril.Machine.MemInterface.V2.Sail.CASStage.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.CASStage.Proofs

open Futex (Word)
open Silmaril.X86.MemoryModel.Tso (Mem)
open _root_.SSA (Val)
open _root_.SSA.RAV (Hist)
open _root_.SSA (FMap)

variable {A : Type}

theorem encode_injective : Function.Injective (encode (A := A)) :=
  fun _ _ eq => BitVec.eq_of_toNat_eq (Val.num.inj eq)

variable [DecidableEq A] [Infinite A] {l : A} {c : AtomicWord.Cmd} {old : Word}
    {b b' : Mem} {V U : SSA.RA.View A} {m m' : SSA.RAV.Mem A} {h : Hist A}

private theorem exchange (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l)
    (d : Val A) :
    let U := SSA.RAV.Atomic.casVw l V h.last h.lastTs
    (SSA.RAV.Atomic.mach A).ActStep ⟨.inr .xchg, ((l, d), V)⟩ m ∅ (h.lastVal, U)
      (m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (d, U)⟩) := by
  have free : h.msg (h.lastTs + 1) = none := by
    by_contra occupied
    exact Nat.not_succ_le_self _ (Hist.le_lastTs occupied)
  refine ⟨_, (SSA.RAV.Atomic.step_xchg ..).trans (SSA.RAV.Atomic.acc_some e seen), ?_,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  exact ⟨_, _, ⟨_, _, h.reads_last _, free, rfl⟩, rfl⟩

theorem lift_update (same : Agrees c.addr l b m h) (seen : h.firstTs ≤ V.ts l)
    (up : AtomicWord.Update b c old b') :
    ∃ U m' h', Step l c old V m U m' ∧ Agrees c.addr l b' m' h' ∧
      h'.firstTs = h.firstTs ∧ V ≤ U ∧ LatestViews l c old V U h h' := by
  obtain ⟨e, hc, w, data, value⟩ := same
  cases Option.some.inj (data.symm.trans up.1)
  by_cases ok : c.succeeds old = true
  · let U := SSA.RAV.Atomic.casVw l V h.last h.lastTs
    let h' := h.add (h.lastTs + 1) (Nat.succ_pos _) (encode c.desired, U)
    refine ⟨U, m.insert l ⟨h'⟩, h', ?_,
      ⟨FMap.val_insert_self .., hc.add_succ _, c.desired, ?_,
        Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)⟩,
      Hist.firstTs_add _ _ (Nat.lt_succ_self _),
      (SSA.RA.View.le_sup_left _ _).trans (SSA.RA.View.le_sup_left _ _), ?_⟩
    · cases op : c.op with
      | cas expected =>
        have eq : old = expected := by simpa [AtomicWord.Cmd.succeeds, op] using ok
        simp only [Step, op, reply, ite_eq_left eq]
        exact (SSA.CASOutcomes.success_iff e hc).2 ⟨seen, eq ▸ value, rfl, rfl⟩
      | exchangeAcquire | exchangeRelease =>
        simp only [Step, op, ← value]
        exact exchange e seen _
    · simpa only [AtomicWord.Cmd.next, ok, ↓reduceIte] using up.after
    · rw [LatestViews, ite_eq_left ok]
      exact ⟨rfl, Hist.lastVw_add _ _ _ (Nat.lt_succ_self _)⟩
  · have miss := Bool.eq_false_iff.mpr ok
    refine ⟨V ⊔ h.lastVw, m, h, ?_, ⟨e, hc, old, ?_, value⟩, rfl,
      SSA.RA.View.le_sup_left _ _, by simp [LatestViews, ok]⟩
    · cases op : c.op with
      | cas expected =>
        have ne : old ≠ expected := by simpa [AtomicWord.Cmd.succeeds, op] using ok
        simp only [Step, op, reply, ite_eq_right ne]
        refine (SSA.CASOutcomes.mismatch_iff e).2
          ⟨seen, fun eq => ne (encode_injective eq), rfl, h.lastTs, h.lastVw, ?_, rfl⟩
        rw [← value]
        exact h.reads_last _
      | exchangeAcquire | exchangeRelease => simp [AtomicWord.Cmd.succeeds, op] at ok
    · rw [up.mismatch miss]
      exact up.1

theorem read_of_step (same : Agrees c.addr l b m h) (step : Step l c old V m U m')
    (latest : c.succeeds old = true ∨ h.lastTs ≤ V.ts l) :
    Futex.readWord b c.addr = some old := by
  obtain ⟨e, hc, w, data, value⟩ := same
  suffices hh : h.lastVal = encode old by rw [data, encode_injective (value.symm.trans hh)]
  cases op : c.op with
  | cas expected =>
    by_cases eq : old = expected
    · simp only [Step, op, reply, ite_eq_left eq] at step
      rw [eq]
      exact ((SSA.CASOutcomes.success_iff e hc).1 step).2.1
    · simp only [Step, op, reply, ite_eq_right eq] at step
      have caught := latest.resolve_left (by simpa [AtomicWord.Cmd.succeeds, op] using eq)
      obtain ⟨_, _, _, _, _, hr, _⟩ := (SSA.CASOutcomes.mismatch_iff e).1 step
      exact congrArg Prod.fst (hr.eq_last caught).2.symm
  | exchangeAcquire | exchangeRelease =>
    simp only [Step, op] at step
    obtain ⟨_, hs, ho, hb, _⟩ := step
    exact (SSA.RAV.Atomic.xchg_mem_chain hc e hs ho hb).1.symm

variable {T : Type} [DecidableEq T] {t : T}

omit [DecidableEq A] [Infinite A] in
theorem ra_reply_iff {s : RA.State T} (ready : AtomicWord.Ready c.addr s)
    (same : Agrees c.addr l (RA.finalMem s) m h) :
    (∃ s', AtomicWord.ra t c old ⟨t, c, old⟩ s s' ∧ AtomicWord.Ready c.addr s') ↔
      h.lastVal = encode old := by
  obtain ⟨_, _, w, read, eq⟩ := same
  constructor
  · rintro ⟨s', step, _⟩
    rw [eq, Option.some.inj (read.symm.trans (AtomicWord.ra_update step).1)]
  · intro value
    rw [encode_injective (eq.symm.trans value)] at read
    exact AtomicWord.ra_possible t ready read

variable {e : AtomicWord.Event T}

omit [Infinite A] in
theorem payload_iff {s s' : RA.State T} {h' : Hist A} {x : Nat} {y : A}
    (sail : AtomicWord.ra t c old e s s') (src : LatestViews l c old V U h h')
    (hx : ¬ RA.InSpan c.addr.val 4 x) (hy : y ≠ l)
    (hv : V.ts y = s.view t x) (hp : h.lastVw.ts y = AtomicWord.prior s c.addr x) :
    (U.ts y = s'.view t x ∧ h'.lastVw.ts y = AtomicWord.prior s' c.addr x) ↔
      (if c.acquires old then V.ts y ≤ h.lastVw.ts y else h.lastVw.ts y ≤ V.ts y) := by
  obtain ⟨rfl, _, _, finish⟩ := sail
  unfold LatestViews at src
  by_cases ok : c.succeeds old = true
  · rw [ite_eq_left ok] at src finish
    obtain ⟨k, _, later, rfl⟩ := finish
    have atBase : RA.InSpan c.addr.val 4 c.addr.val := by unfold RA.InSpan; omega
    have localEq : U.ts y = max (V.ts y) (h.lastVw.ts y) := by
      rw [src.1, SSA.RAV.Atomic.casVw, SSA.RA.View.sup_pt_ts_ne _ _ hy, SSA.RA.View.sup_ts]
      rfl
    rw [src.2, localEq, hv, hp]
    cases rel : c.releases <;>
      simp [AtomicWord.Cmd.acquires, ok, rel, AtomicWord.prior, AtomicWord.commit,
        RA.released, RA.advance, RA.join, hx, ite_eq_left atBase, later.le]
  · rw [ite_eq_right ok] at src finish
    subst s'
    rw [src.1, src.2, SSA.RA.View.sup_ts, hv, hp]
    simp [AtomicWord.Cmd.acquires, ok, AtomicWord.miss, AtomicWord.prior,
      RA.released, RA.advance, hx]

end Silmaril.Machine.MemInterface.V2.Sail.CASStage.Proofs
