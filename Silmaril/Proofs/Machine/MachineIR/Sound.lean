module

public import Silmaril.Machine.MachineIR.Defs
import Silmaril.X86.Bir9.X.Thms
import Silmaril.X86.Str9FsXN.Thms

public section
namespace Silmaril.Proofs.Machine.MachineIR
open Silmaril.Machine.MachineIR
open Silmaril.X86 hiding State fetch

theorem stmt_length {st : Bir9.Stmt} {a b : Bir9.Env} (h : st.run a = .ok b) :
    b.vals.length = Scope.next a.vals.length st := by
  cases st <;> simp only [Bir9.Stmt.run] at h <;>
    (try split at h) <;> cases h <;> simp [Scope.next, Bir9.Env.push]

theorem scope_suffix {b : Bir9.Block} (done todo : List Bir9.Stmt) (a t : Bir9.Env)
    (hw : Scope.check b (done ++ todo) a.vals.length = true)
    (hr : Bir9.runStmts done a = .ok t) : Scope.check b todo t.vals.length = true := by
  induction done generalizing a with
  | nil => cases hr; exact hw
  | cons st rest ih =>
    simp only [List.cons_append, Scope.check, Bool.and_eq_true] at hw
    cases h : st.run a with
    | error f => simp [Bir9.runStmts, h] at hr
    | ok u =>
      simp only [Bir9.runStmts, h] at hr
      exact ih u (by rw [stmt_length h]; exact hw.2) hr

private theorem listed (i : Ext9.Instr) (n : Nat) (s : Bir9.XState) (m : Silmaril.Process.Memory) :
    (listing i).exec s m n = Bir9.liftR s.xmm (Ext9.exec i s.core m n) := by
  cases i with
  | ext8 j => cases j <;> rfl
  | new j => rfl

private theorem one (i : Ext9.Instr) (n : Nat) (s : State) (b : Bir9.Block)
    (h : Bir9X.liftBlockX [(listing i, n)] = some b) :
    (Op.bir b).eval s = s.integer (Ext9.exec i s.cpu.core s.memory n) := by
  simp only [Op.eval]
  rw [← Bir9X.liftBlockX_sound h]
  simp only [Bir9X.execBlockX, listed]
  cases Ext9.exec i s.cpu.core s.memory n <;> rfl

theorem lower_sound (i : Source) (n : Nat) (s : State) :
    (lower i n).eval s = i.exec n s := by
  unfold lower
  split
  · split
    · split
      · apply one; assumption
      · rfl
    · rfl
  · rfl

theorem lower_scoped (i : Source) (n : Nat) {b : Bir9.Block} (h : lower i n = .bir b) :
    Scope.block b = true := by
  unfold lower at h
  split at h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

theorem validate_sound {bytes : List Byte} {op : Op} (h : validate bytes op = true) :
    ∃ i, decodeExact bytes = some i ∧
      (∀ s, op.eval s = i.exec bytes.length s) ∧
      (∀ b, op = .bir b → Scope.block b = true) := by
  have hc := of_decide_eq_true h
  unfold compile at hc
  cases hd : decodeExact bytes with
  | none => rw [hd] at hc; cases hc
  | some i =>
    rw [hd] at hc
    cases hc
    exact ⟨i, rfl, lower_sound i _, fun _ => lower_scoped i _⟩

theorem fetch_exact {s : State} {i : Source} {bs : List Byte} (h : fetch s = .ok (i, bs)) :
    decodeExact bs = some i ∧ s.memory.fetchBytes s.cpu.core.rip.toNat bs.length = some bs := by
  unfold fetch at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i good
        cases h
        exact ⟨good.1, by rwa [good.2]⟩
      · cases h

theorem checkedStep_sound {code : Code} {s : State} {out : Result}
    (h : checkedStep code s = .ok out) : sourceStep s = .ok out := by
  unfold checkedStep checkedWith at h
  split at h
  · cases h
  · cases hf : fetch s with
    | error r => rw [hf] at h; cases h
    | ok pair =>
      obtain ⟨i, bs⟩ := pair
      rw [hf] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hv
          obtain ⟨j, hd, he, _⟩ := validate_sound hv
          rw [(fetch_exact hf).1] at hd
          cases hd
          rw [he s] at h
          rw [sourceStep, hf]
          exact h
        · cases h

theorem run_sound (k : Nat) (code : Code) (s : State) {out : Result}
    (h : run (checkedStep code) k s = .ok out) : run sourceStep k s = .ok out := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    cases hs : checkedStep code s with
    | error r => simp [run, hs] at h
    | ok result =>
      simp only [run, hs] at h
      simp only [run, checkedStep_sound hs]
      cases result with
      | error f => exact h
      | ok t => exact ih t h

/-- Fetch correspondence with the independent open-machine listing law. -/
theorem integer_retirement {s t : State} {bytes : List Byte} {i : Str9FsXN.Instr}
    (loaded : s.memory.fetchBytes s.cpu.core.rip.toNat bytes.length = some bytes)
    (hd : Str9FsXN.decode bytes = some (i, bytes.length))
    (hr : (lower (.int i) bytes.length).eval s = .ok t) :
    Str9FsXN.step s.legacy = some t.legacy ∧ t.cpu.mxcsr = s.cpu.mxcsr := by
  rw [lower_sound] at hr
  simp only [Source.exec, State.integer] at hr
  split at hr <;> cases hr
  refine ⟨?_, rfl⟩
  apply Str9FsXN.step_of_listed (x := s.legacy) (base := s.cpu.core.rip)
    (code := bytes) (o := 0) (l := bytes.length) (i := i) loaded
  · simp [State.legacy]
  · simp
  · simpa using hd
  · assumption

theorem simd_retirement {s t : State} {bytes : List Byte} {i : Sse9.Instr}
    (loaded : s.memory.fetchBytes s.cpu.core.rip.toNat bytes.length = some bytes)
    (hd : Str9FsX.decodeSseL bytes = some (i, bytes.length))
    (hr : (lower (.simd i) bytes.length).eval s = .ok t) :
    Str9FsXN.step s.legacy = some t.legacy ∧ t.cpu.mxcsr = s.cpu.mxcsr := by
  rw [lower_sound] at hr
  simp only [Source.exec] at hr
  split at hr <;> cases hr
  refine ⟨?_, rfl⟩
  apply Str9FsXN.step_of_listed_sse (x := s.legacy) (base := s.cpu.core.rip)
    (code := bytes) (o := 0) (l := bytes.length) (i := i) loaded
  · simp [State.legacy]
  · simp
  · simpa using hd
  · assumption

end Silmaril.Proofs.Machine.MachineIR
