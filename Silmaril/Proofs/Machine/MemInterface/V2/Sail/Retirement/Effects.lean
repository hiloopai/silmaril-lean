module

public import Silmaril.Machine.MemInterface.V2.Sail.Retirement.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Retirement.Proofs

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.Bir9 (Block Env Stmt runStmts)
open Silmaril.X86.Ext (leValue leBytes loadN storeN)
open V2.X86 V2.X86.Bridge

variable {m n : Process.Memory} {a k : Nat} {bs : List Byte} {v v' : Env} {st : Stmt}

private theorem backing (m : Process.Memory) (a k : Nat) :
    Process.Memory.readBacking m.bytes a k = readMem (heap m) a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Process.Memory.readBacking, ih, readMem]
    cases hx : heap m a <;> cases readMem (heap m) (a + 1) k <;> simp_all [heap]

theorem read_iff : m.readBytes a k = some bs ↔
    m.Permitted .read a k ∧ readMem (heap m) a k = some bs := by
  simp [Process.Memory.readBytes, Process.Memory.readWith, Process.Memory.Permitted, backing]

private theorem length_eq {u : Mem} (h : readMem u a k = some bs) : bs.length = k := by
  induction k generalizing a bs with
  | zero => cases h; rfl
  | succ k ih =>
    simp only [readMem] at h
    split at h
    · cases h; simp only [List.length_cons]; congr 1; apply ih; assumption
    · contradiction

theorem write_heap (h : m.writeBytes a bs = some n) : heap n = writeMem (heap m) a bs := by
  funext x
  by_cases hx : RA.InSpan a bs.length x
  · have bound : x - a < bs.length := by unfold RA.InSpan at hx; omega
    have eq := Process.Memory.writeBytes_get h (x - a) bound
    rw [Nat.add_sub_of_le hx.1] at eq
    simpa [heap, writeMem, entryByte, hx.1, bound] using eq
  · rw [writeMem, (RA.entry_none ..).mpr hx]
    exact (Process.Memory.writeBytes_writesOnly h).2 x (by unfold RA.InSpan at hx; omega)

private theorem bytes_roundtrip (bs : List Byte) :
    readResultToBytes _ (bytesToReadResult bs rfl) = bs := by
  simp [readResultToBytes, bytesToReadResult]

private theorem read_offer (a : BitVec 64) (bs : List Byte) :
    ∃ cmd r, Control.Observes () cmd r (.load () a.toNat bs) := by
  let reply := bytesToReadResult bs rfl
  have obs := Control.Observes.load (t := ()) bs.length ⟨readAcc, a, ()⟩ rfl reply
  rw [bytes_roundtrip] at obs
  exact ⟨_, _, obs⟩

private theorem write_offer (a : BitVec 64) (bs : List Byte) :
    ∃ cmd r, Control.Observes () cmd r (.store () a.toNat bs) := by
  let data := (bytesToReadResult bs rfl).bytes
  have obs := Control.Observes.store (t := ()) bs.length ⟨writeAcc, a, ()⟩ rfl data Fin.elim0
  rw [show dataToBytes _ data = bs from bytes_roundtrip bs] at obs
  exact ⟨_, _, obs⟩

theorem offers {e : XEvent Unit} (h : Effect v st e v') :
    ∃ cmd r, Control.Observes () cmd r e := by
  cases h with
  | load | pop => exact read_offer _ _
  | store | push => exact write_offer _ _

theorem stays (h : st.run v = .ok v') (pureStep : localOnly st) : v'.mem = v.mem := by
  cases st <;> simp only [localOnly] at pureStep
  all_goals simp only [Stmt.run] at h
  all_goals first | contradiction | (split at h <;> cases h); rfl

theorem extract (h : st.run v = .ok v') : localOnly st ∨
    ∃ e, Effect v st e v' ∧ SCStep (heap v.mem) e (heap v'.mem) := by
  cases st with
  | cond | align | trap | chk => exact .inl trivial
  | load k a =>
    simp only [Stmt.run, loadN] at h
    cases eq : v.mem.readBytes (a.den v).toNat k <;> simp [eq] at h
    subst v'
    obtain ⟨perm, data⟩ := read_iff.mp eq
    have len := length_eq data
    exact .inr ⟨_, .load perm len, .load _ _ _ _ (by rwa [len])⟩
  | pop a =>
    simp only [Stmt.run] at h
    cases eq : v.mem.readBytes (a.den v).toNat 8 with
    | none => simp [eq] at h
    | some bs =>
      cases hw : Silmaril.X86.wordOfBytes? bs <;> simp [eq, hw] at h
      subst v'
      obtain ⟨perm, data⟩ := read_iff.mp eq
      have len := length_eq data
      exact .inr ⟨_, .pop perm len hw, .load _ _ _ _ (by rwa [len])⟩
  | store k a x =>
    cases eq : v.mem.writeBytes (a.den v).toNat (leBytes (x.den v) k) <;>
      simp [Stmt.run, storeN, eq] at h
    subst v'
    exact .inr ⟨_, .store eq, by rw [write_heap eq]; exact .store _ _ _ _⟩
  | push a x =>
    cases eq : v.mem.writeBytes (a.den v).toNat (LittleEndian.encodeWords [x.den v]) <;>
      simp [Stmt.run, eq] at h
    subst v'
    exact .inr ⟨_, .push eq, by rw [write_heap eq]; exact .store _ _ _ _⟩

theorem recover {e : XEvent Unit} {u : Mem} (eff : Effect v st e v')
    (mem : SCStep (heap v.mem) e u) : st.run v = .ok v' ∧ heap v'.mem = u := by
  cases eff <;> cases mem
  case load.load perm len data =>
    rw [len] at data
    exact ⟨by simp [Stmt.run, loadN, read_iff.mpr ⟨perm, data⟩], rfl⟩
  case pop.load perm len hw data =>
    rw [len] at data
    exact ⟨by simp [Stmt.run, read_iff.mpr ⟨perm, data⟩, hw], rfl⟩
  case store.store eq => exact ⟨by simp [Stmt.run, storeN, eq], write_heap eq⟩
  case push.store eq => exact ⟨by simp [Stmt.run, eq], write_heap eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.Retirement.Proofs
