module

public import Silmaril.Machine.BPF.LoopBridge.Defs
import Silmaril.Machine.BPF.Extended.Thms

public section

namespace Silmaril.Proofs.Machine.BPF.LoopBridge

open Silmaril.Machine.BPF Silmaril.Machine.BPF.LoopBridge
open ISA ISA.Extended
open Silmaril.Machine.BPF.Extended

variable {σ : Type} (cfg : Config) (p : List Concrete) (d : Driver Imm KfuncId σ)
variable (s : State σ) (pc : Int) (a k : Word)

private theorem put_same (rs : Registers) (i : Reg) (x y : Word) :
    (rs.put i x).put i y = rs.put i y := by
  funext j
  simp [Registers.put]
  split <;> simp_all

private theorem put_counter (rs : Registers) (x y z : Word) :
    ((rs.put 1 x).put 0 y).put 1 z = (rs.put 1 z).put 0 y := by
  funext j
  by_cases h : j = 1#4 <;> simp [Registers.put, h]

private theorem step_add (h : fetch p pc = some addTerm) :
    step cfg p (d 0) (checkpoint s pc a k) =
      .next (checkpoint s (pc + 1) (a + k) k) := by
  simp only [step, dispatch, checkpoint, h, addTerm]
  change StepResult.next { s with pc := pc + 1, regs :=
    ((s.regs.put 1 k).put 0 a).put 0 (alu .w64 .add a k) } = _
  rw [put_same]
  simp only [alu, aluBits, bits, BitVec.setWidth_eq]
  rfl

private theorem step_sub (h : fetch p pc = some decrement) :
    step cfg p (d 0) (checkpoint s pc a k) =
      .next (checkpoint s (pc + 1) a (k - 1)) := by
  simp only [step, dispatch, checkpoint, h, decrement]
  change StepResult.next { s with pc := pc + 1, regs :=
    ((s.regs.put 1 k).put 0 a).put 1 (alu .w64 .sub k 1) } = _
  rw [put_counter]
  simp only [alu, aluBits, bits, BitVec.setWidth_eq]
  rfl

private theorem step_exit (h : fetch p pc = some (.core .exit)) (top : s.callers = []) :
    step cfg p (d 0) (checkpoint s pc a k) =
      .stop (.exit a) (checkpoint s pc a k) := by
  simp only [step, dispatch, checkpoint, h]
  change leave _ a = _
  simp [leave, top]

private theorem step_clear (w : World σ) (h : fetch p 0 = some clear) :
    step cfg p (d 0) (initial w k) =
      .next (checkpoint (initial w k) 1 0 k) := by
  simp only [step, dispatch, initial, h, clear, checkpoint, put_same]
  rfl

private theorem step_guard :
    step cfg countdown (d 0) (checkpoint s 1 a k) =
      .next (checkpoint s (if k = 0 then 5 else 2) a k) := by
  change StepResult.next (if compare .w64 .eq k 0 then checkpoint s 5 a k
    else checkpoint s 2 a k) = _
  by_cases h : k = 0#64 <;> simp [Silmaril.Machine.BPF.Extended.compare, bits, h]
  intro he
  change decide (k = 0#64) = true at he
  exact (h (of_decide_eq_true he)).elim

private theorem step_back :
    step cfg countdown (d 0) (checkpoint s 4 a k) = .next (checkpoint s 1 a k) := rfl

private def total : Nat → Word → Word
  | 0, a => a
  | n + 1, a => total n (a + BitVec.ofNat 64 (n + 1))

private theorem walk_total (n seen : Nat) :
    Loops.walk addIndex (List.range n).reverse seen a = ⟨seen + n, .more, total n a⟩ := by
  induction n generalizing a seen with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, Loops.walk, addIndex, total, ih]
    congr 1
    omega

private theorem run_next {t : State σ} {n : Nat}
    (edge : step cfg p (d 0) s = .next t) :
    run cfg p d (n + 1) s = run cfg p d.tail n t := by
  rw [run, edge]

private theorem counter_pred (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem loop_run (n : Nat) (fits : n < 2^64) (top : s.callers = []) :
    run cfg countdown d (4 * n + 2) (checkpoint s 1 a (BitVec.ofNat 64 n)) =
      .stop (.exit (total n a)) (checkpoint s 5 (total n a) 0) := by
  induction n generalizing a d with
  | zero =>
    rw [run_next _ _ _ _ (step_guard ..)]
    change run cfg countdown _ 1 (checkpoint s 5 a 0) = _
    rw [run, step_exit _ _ _ _ _ _ _ rfl top]
    rfl
  | succ n ih =>
    have nz : BitVec.ofNat 64 (n + 1) ≠ 0 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at eq
      change n + 1 = 0 at eq
      omega
    rw [show 4 * (n + 1) + 2 = (4 * n + 2) + 1 + 1 + 1 + 1 by omega,
      run_next _ _ _ _ (step_guard ..), ite_eq_right nz,
      run_next _ _ _ _ (step_add _ countdown _ _ 2 _ _ rfl),
      show (2 : Int) + 1 = 3 by rfl,
      run_next _ _ _ _ (step_sub _ countdown _ _ 3 _ _ rfl),
      show (3 : Int) + 1 = 4 by rfl,
      counter_pred, run_next _ _ _ _ (step_back ..)]
    exact ih _ _ (by omega)

/-- A suffix agrees with instruction fetch at every nonnegative slot offset. -/
private def Located (p : List Concrete) (pc : Int) (tail : List Concrete) : Prop :=
  ∀ j : Int, 0 ≤ j → fetch p (pc + j) = fetch tail j

private theorem located_head {p : List Concrete} {pc : Int} {i : Concrete} {xs : List Concrete}
    (loc : Located p pc (i :: xs)) : fetch p pc = some i := by
  simpa [fetch] using loc 0 (by omega)

private theorem located_tail {p : List Concrete} {pc : Int} {i : Concrete} {xs : List Concrete}
    (loc : Located p pc (i :: xs)) (one : i.slots = 1) : Located p (pc + 1) xs := by
  intro j hj
  rw [Int.add_assoc, loc (1 + j) (by omega), fetch, one]
  simp only [ite_eq_right (show 1 + j ≠ 0 by omega)]
  split
  · omega
  · congr 1
    omega

private theorem copies_run (n : Nat) (top : s.callers = []) (loc : Located p pc (copies n)) :
    run cfg p d (2 * n + 1) (checkpoint s pc a (BitVec.ofNat 64 n)) =
      .stop (.exit (total n a)) (checkpoint s (pc + 2 * n) (total n a) 0) := by
  induction n generalizing d pc a with
  | zero =>
    rw [run, step_exit _ _ _ _ _ _ _ (located_head loc) top]
    simp [total]
  | succ n ih =>
    have afterAdd := located_tail loc rfl
    have afterSub := located_tail afterAdd rfl
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
      run_next _ _ _ _ (step_add _ _ _ _ _ _ _ (located_head loc)),
      run_next _ _ _ _ (step_sub _ _ _ _ _ _ _ (located_head afterAdd)),
      counter_pred, ih _ _ _ afterSub, total,
      show pc + 1 + 1 + 2 * (n : Int) = pc + 2 * ((n + 1 : Nat) : Int) by omega]

theorem countdown_valid (profile : Profile) : countdown.all (wellFormed profile .all) := by
  cases profile <;> decide

theorem unrolled_valid (profile : Profile) (n : Nat) :
    (unrolled n).all (wellFormed profile .all) := by
  have ok : (copies n).all (wellFormed profile .all) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  exact ok

theorem countdown_bytes (cfg : Config) (profile : Profile) (w : World σ)
    (d : Driver Imm KfuncId σ) (n : Nat) (fits : n < 2^64) :
    let s := initial w (BitVec.ofNat 64 n)
    let a := (sequence n).state
    execute cfg profile countdown d (4 * n + 3) s =
      .stop (.exit a) (checkpoint s 5 a 0) := by
  dsimp only
  rw [execute, runBytes_encode (countdown_valid profile), sequence, walk_total,
    run_next _ _ _ _ (step_clear _ countdown _ _ _ rfl)]
  exact loop_run _ _ _ _ _ fits rfl

theorem unrolled_bytes (cfg : Config) (profile : Profile) (w : World σ)
    (d : Driver Imm KfuncId σ) (n : Nat) :
    let s := initial w (BitVec.ofNat 64 n)
    let a := (sequence n).state
    execute cfg profile (unrolled n) d (2 * n + 2) s =
      .stop (.exit a) (checkpoint s (1 + 2 * n) a 0) := by
  dsimp only
  rw [execute, runBytes_encode (unrolled_valid profile n), sequence, walk_total,
    run_next _ _ _ _ (step_clear _ (unrolled n) _ _ _ rfl)]
  have loc : Located (unrolled n) 0 (clear :: copies n) := by
    intro j _
    simp [unrolled]
  exact copies_run _ _ _ _ _ _ n rfl (located_tail loc rfl)

theorem sequence_count (n : Nat) : (sequence n).visits = n ∧ (sequence n).control = .more := by
  simp [sequence, walk_total]

theorem unrolling (cfg : Config) (profile : Profile) (w : World σ)
    (d : Driver Imm KfuncId σ) (n : Nat) (fits : n < 2^64) :
    let s := initial w (BitVec.ofNat 64 n)
    let loop := execute cfg profile countdown d (4 * n + 3) s
    let straight := execute cfg profile (unrolled n) d (2 * n + 2) s
    loop.reason? = straight.reason? ∧ loop.state = { straight.state with pc := 5 } := by
  dsimp only
  rw [countdown_bytes cfg profile w d n fits, unrolled_bytes]
  exact ⟨rfl, rfl⟩

/-- An EXIT witness for one budget rules out faults at every budget as
both stop results would persist to their common extension. -/
theorem execute_no_fault (cfg : Config) (profile : Profile) (p : List Concrete)
    (d : Driver Imm KfuncId σ) (s : State σ) (fuel : Nat) (v : Word) (last : State σ)
    (ok : p.all (wellFormed profile .all))
    (exits : execute cfg profile p d fuel s = .stop (.exit v) last)
    (k : Nat) (fault : Fault) (t : State σ) :
    execute cfg profile p d k s ≠ .stop (.fault fault) t := by
  intro bad
  simp only [execute, runBytes_encode ok] at exits bad
  have h := run_stop_add exits k
  rw [Nat.add_comm, run_stop_add bad fuel] at h
  cases h

end Silmaril.Proofs.Machine.BPF.LoopBridge
