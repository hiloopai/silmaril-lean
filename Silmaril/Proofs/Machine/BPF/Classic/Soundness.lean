module

public import Silmaril.Machine.BPF.Classic.Defs

/-! Local obligations from the backward scan imply a forward invariant. -/

public section
namespace Silmaril.Proofs.Machine.BPF.Classic

open Silmaril.Machine.BPF.Classic
open Silmaril.Machine.BPF.ISA.Classic (Insn Register)

variable {p : Program} {e : Env} {s : State} {table : List Mask}

private def Certified (p : Program) (pc : Nat) (ms : List Mask) : Prop :=
  ∀ d need, ms[d]? = some need →
    ∃ i, p[pc + d]? = some i ∧ requirements i (ms.drop (d + 1)) = some need

private theorem scan_certified (pc : Nat) (tail : List Mask)
    (hc : Certified p pc tail) (h : scan p pc tail = some table) :
    Certified p 0 table := by
  induction pc generalizing tail with
  | zero =>
    cases Option.some.inj h
    exact hc
  | succ pc ih =>
    simp only [scan, bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, m, hm, hs⟩ := h
    apply ih (m :: tail) _ hs
    intro d need hd
    cases d with
    | zero =>
      cases Option.some.inj hd
      exact ⟨i, hi, hm⟩
    | succ d =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc d need hd

private theorem certified (h : analyze p = some table) : Certified p 0 table := by
  unfold analyze at h
  split at h
  · exact scan_certified p.size [] (by simp [Certified]) h
  · contradiction

private theorem scan_length (pc : Nat) (tail : List Mask)
    (h : scan p pc tail = some table) : table.length = pc + tail.length := by
  induction pc generalizing tail with
  | zero => simpa using congrArg List.length (Option.some.inj h).symm
  | succ pc ih =>
    simp only [scan, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, m, _, h⟩ := h
    have := ih (m :: tail) h
    simp only [List.length_cons] at this
    omega

theorem analyze_size (h : analyze p = some table) :
    0 < p.size ∧ p.size ≤ 4096 ∧ table.length = p.size := by
  unfold analyze at h
  split at h
  · rename_i bounds
    exact ⟨bounds.1, bounds.2, scan_length p.size [] h⟩
  · contradiction

private theorem requirements_valid {i : Insn} {tail : List Mask} {need : Mask}
    (h : requirements i tail = some need) : validOperands i = true := by
  by_cases hi : validOperands i = true
  · exact hi
  · unfold requirements at h
    rw [ite_eq_right hi] at h
    contradiction

theorem analyze_at (h : analyze p = some table) (pc : Nat) (lt : pc < p.size) :
    validOperands p[pc] = true ∧
      requirements p[pc] (table.drop (pc + 1)) = table[pc]? := by
  have blt : pc < table.length := by rw [(analyze_size h).2.2]; exact lt
  have hm := List.getElem?_eq_getElem blt
  obtain ⟨i, hi, req⟩ := certified h pc _ hm
  simp only [Nat.zero_add, Array.getElem?_eq_getElem lt, Option.some.injEq] at hi
  subst i
  exact ⟨requirements_valid req, req.trans hm.symm⟩

private theorem slot_bit (j k : Word) :
    (slot k).getLsbD j.toNat = true ↔ j.toNat < 16 ∧ j = k := by
  simp [slot, ← BitVec.toNat_inj]
  omega

private theorem init_or {mem : Scratch} {t f : Mask} (h : Initialized mem (t ||| f)) :
    Initialized mem t ∧ Initialized mem f := by
  constructor <;> intro k hk <;> apply h <;> simp [hk]

private theorem init_store {m : Mask} {k : Word} (v : Word)
    (h : Initialized s.mem (m &&& ~~~(slot k))) : Initialized (s.store k v).mem m := by
  intro j hj
  by_cases eq : j = k
  · simp [State.store, eq]
  · simp only [State.store, eq, ↓reduceIte]
    apply h
    have lt : j.toNat < 16 := by
      apply Nat.lt_of_not_ge; intro hn
      simp [BitVec.getLsbD_of_ge m _ hn] at hj
    have off : (slot k).getLsbD j.toNat = false := by
      simp [← Bool.not_eq_true, slot_bit, eq]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hj, off]
    simp [lt]

private theorem advance_ok {m : Mask} {d : Nat}
    (hm : (table.drop (s.pc + 1))[d]? = some m) (init : Initialized s.mem m) :
    Progress table s.pc (.next (s.advance d)) := by
  refine ⟨by simp [State.advance]; omega, m, ?_, init⟩
  simpa [State.advance] using hm

private theorem write_ok {m : Mask} (r : Register) (v : Except Halt Word)
    (hm : (table.drop (s.pc + 1))[0]? = some m) (init : Initialized s.mem m) :
    Progress table s.pc (writeResult s r v) := by
  cases v with
  | error _ => trivial
  | ok w =>
    cases r with
    | a => exact advance_ok (s := s.set .a w) hm init
    | x => exact advance_ok (s := s.set .x w) hm init

private theorem execute_ok {m : Mask} {i : Insn}
    (h : requirements i (table.drop (s.pc + 1)) = some m)
    (init : Initialized s.mem m) : Progress table s.pc (execute e s i) := by
  have valid := requirements_valid h
  unfold requirements at h
  unfold execute
  rw [ite_eq_left valid] at h ⊢
  cases i with
  | loadMem r k =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨n, hn, rfl⟩ := h
    obtain ⟨next, read⟩ := init_or init
    have hk : k.toNat < 16 := by simpa [validOperands] using valid
    have written := read k ((slot_bit k k).mpr ⟨hk, rfl⟩)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp written
    simp only [hv]
    exact write_ok r (.ok v) hn next
  | store r k =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨n, hn, rfl⟩ := h
    exact advance_ok (s := s.store k (s.get r)) hn (init_store _ init)
  | ja k => exact advance_ok h init
  | jump op src jt jf =>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨t, ht, f, hf, rfl⟩ := h
    obtain ⟨it, iff⟩ := init_or init
    dsimp only
    split
    · exact advance_ok ht it
    · exact advance_ok hf iff
  | retA | retK _ => trivial
  | loadImm _ _ | loadLen _ | loadAbs _ _ | loadInd _ _ | loadMsh _
  | alu _ _ | neg | tax | txa =>
    dsimp only at h ⊢
    apply write_ok _ _ h init

theorem progress (h : analyze p = some table) (ready : Ready table s) :
    s.pc < p.size ∧ Progress table s.pc (step p e s) := by
  obtain ⟨need, hm, init⟩ := ready
  obtain ⟨i, hi, req⟩ := certified h s.pc need hm
  simp only [Nat.zero_add] at hi
  have lt : s.pc < p.size := (Array.getElem?_eq_some_iff.mp hi).1
  simp only [step, hi]
  exact ⟨lt, execute_ok req init⟩

theorem verify_ready (h : verify p = true) :
    ∃ ms, analyze p = some ms ∧ Ready ms {} := by
  unfold verify at h
  split at h
  · rename_i m tail hs
    have hm : m = 0 := beq_iff_eq.mp h
    subst m
    exact ⟨0 :: tail, hs, 0, rfl, by simp [Initialized]⟩
  · contradiction

theorem terminates (h : analyze p = some table) (ready : Ready table s) :
    ∃ n v, s.pc + n ≤ p.size ∧ Executes p e s n v := by
  suffices ∀ fuel : Nat, p.size ≤ s.pc + fuel →
      ∃ n v, s.pc + n ≤ p.size ∧ Executes p e s n v by
    exact this p.size (by omega)
  intro fuel
  induction fuel generalizing s with
  | zero =>
    have lt := (progress (e := e) h ready).1
    omega
  | succ fuel ih =>
    intro bound
    obtain ⟨lt, ok⟩ := progress (e := e) h ready
    cases hs : step p e s with
    | ub f => simp [hs, Progress] at ok
    | halt v => exact ⟨1, v, lt, .stop hs⟩
    | next t =>
      rw [hs] at ok
      obtain ⟨forward, rt⟩ := ok
      obtain ⟨n, v, bn, ex⟩ := ih rt (by omega)
      exact ⟨n + 1, v, by omega, .more hs ex⟩

theorem run_of_executes {n fuel : Nat} {v : Halt} (ex : Executes p e s n v)
    (enough : n ≤ fuel) : run p e fuel s = .halt v := by
  induction ex generalizing fuel with
  | stop hs =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [run, hs]
  | more hs _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel => simpa [run, hs] using ih (fuel := fuel) (by omega)

theorem verify_sound (h : verify p = true) (e : Env) :
    ∃ v, run p e p.size {} = .halt v ∧ eval p e = .halt v := by
  obtain ⟨ms, ha, hr⟩ := verify_ready h
  obtain ⟨n, v, bn, ex⟩ := terminates (e := e) ha hr
  exact ⟨v, run_of_executes ex (by omega), run_of_executes ex (by omega)⟩

private theorem write_forward {r : Register} {v : Except Halt Word} {t : State}
    (h : writeResult s r v = .next t) : s.pc < t.pc := by
  cases v with
  | error _ => contradiction
  | ok w =>
    cases Step.next.inj h
    cases r <;> simp [State.advance, State.set]

theorem step_forward {t : State} (h : step p e s = .next t) : s.pc < t.pc := by
  unfold step at h
  split at h
  · contradiction
  · rename_i i hi
    unfold execute at h
    split at h
    · cases i with
      | loadMem _ _ =>
        dsimp only at h
        split at h
        · exact write_forward h
        · contradiction
      | retA | retK _ => contradiction
      | ja _ | jump _ _ _ _ | store _ _ =>
        cases Step.next.inj h
        dsimp [State.advance, State.store]
        omega
      | loadImm _ _ | loadLen _ | loadAbs _ _ | loadInd _ _ | loadMsh _
      | alu _ _ | neg | tax | txa => exact write_forward h
    · contradiction

theorem eval_ne_exhausted (p : Program) (e : Env) : eval p e ≠ .exhausted := by
  suffices ∀ fuel s, p.size ≤ s.pc + fuel → run p e (fuel + 1) s ≠ .exhausted by
    exact this p.size {} (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro s hs
    have missed : p[s.pc]? = none := by simp [show p.size ≤ s.pc by omega]
    simp [run, step, missed]
  | succ fuel ih =>
    intro s hs
    rw [run]
    cases ht : step p e s with
    | next t =>
      have := step_forward ht
      exact ih t (by omega)
    | halt _ | ub _ => simp

end Silmaril.Proofs.Machine.BPF.Classic
