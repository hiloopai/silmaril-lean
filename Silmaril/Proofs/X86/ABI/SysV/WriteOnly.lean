module

public import Silmaril.X86.ABI.SysV.Examples.Defs
import Silmaril.X86.ABI.SysV.Thms

public section
namespace Silmaril.Proofs.X86.ABI.SysV.WriteOnly

open Silmaril.X86.ABI.SysV Silmaril.X86.ABI.SysV.Examples.WriteOnly
open Silmaril.Machine.SystemV.Abi
open Silmaril.Process (Memory)

private def planAt (c : Ffi.Call) : Plan :=
  planObjects (.indirect 24 8) (entrySP c + 8) false [] []

private theorem planned (c : Ffi.Call) : signature.atCall c = .ok (planAt c) := by rfl

theorem pre : Precondition signature arguments invocation unaliased := by
  refine ⟨planAt invocation, planned invocation, rfl, trivial, trivial, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, ?_⟩
  · decide +kernel
  · decide +kernel
  · change initial.machine.memory.readWith .read 4088 link.length = some link
    exact Memory.readWith_eq _ _ _ _ (by decide +kernel) (Memory.install_get ∅ 4088 link)
  · refine ⟨8192, rfl, rfl, by decide, by decide, by decide +kernel,
      .inr (by decide +kernel), ?_, ⟨rfl, rfl⟩⟩
    change ∀ a ∈ ([] : List Allocation), _
    simp
  · exact fun h => Bool.noConfusion h

private theorem returned {unaliased : Nat → Nat → Prop} (c : Ffi.Call) (m : Memory) (p : Plan)
    (ok : Entry signature arguments c unaliased p) : Ffi.Return c (finish c m) := by
  refine ⟨rfl, rfl, ?_, ok.direction, ok.x87Mode, rfl, rfl, rfl⟩
  intro reg saved
  rcases (Silmaril.X86.sysv64_mem_calleeSaved reg).mp saved with h | h | h | h | h | h <;>
    subst reg <;> rfl

private theorem representation :
    Encodes triple answer.value (some (.bits 192 (12 + 34 * 2^64 + 56 * 2^128))) := by
  constructor
  · decide +kernel
  · exact ⟨rfl, rfl, rfl, trivial⟩

theorem realizes {unaliased : Nat → Nat → Prop} (c : Ffi.Call) (ok : Precondition signature arguments c unaliased) :
    ∃ final, produce c = some final ∧
      Postcondition signature answer c final (fun _ => False) := by
  obtain ⟨p, entry⟩ := ok
  have eq : p = planAt c := Except.ok.inj (entry.planned.symm.trans (planned c))
  subst p
  obtain ⟨addr, storage, rdi, _, _, permitted, _, _, _⟩ := entry.sret
  let before := c.initial.machine.memory
  let m := { before with bytes := Memory.install before.bytes addr bytes }
  have written : before.writeBytes addr bytes = some m := by
    change before.checkSpan .write addr bytes.length = true at permitted
    simp only [Memory.writeBytes, permitted, ↓reduceIte, m]
  let final := finish c m
  refine ⟨final, ?_, planAt c, planned c, returned c m _ entry, entry.fs, ?_, ?_⟩
  · unfold produce
    rw [rdi, written]
    rfl
  · constructor
    · have observed := observeOutput_written final before addr 0 bytes written
      change observeOutput final ⟨0, 24, .memory addr⟩ =
        some (12 + 34 * 2^64 + 56 * 2^128) at observed
      rw [storage]
      change Encodes triple answer.value (gather (observeOutput final) [⟨0, 24, .memory addr⟩])
      rw [gather, observed]
      simpa [gather, Pattern.insert, Pattern.bits] using representation
    · intro x hx
      have : addr = x := Option.some.inj (storage.symm.trans hx)
      exact rdi.trans this
  · have within := (Memory.writesOnly_iff_writesWithin _ _ _ _).mp
      (Memory.writeBytes_writesOnly written)
    refine within.mono (fun x hx => .inr ?_)
    rw [storage]
    exact hx

theorem fixture :
    Precondition signature arguments invocation unaliased ∧
    ∃ final, produce invocation = some final ∧
      Postcondition signature answer invocation final (fun _ => False) ∧
      final.machine.memory.readBytes 8192 24 = none ∧
      readReturn signature invocation final (resultTags _ answer.value) = some answer := by
  obtain ⟨final, run, post⟩ := realizes invocation pre
  refine ⟨pre, final, run, post, ?_, postcondition_reads _ _ _ _ _ post⟩
  obtain ⟨_, _, _, _, _, frame⟩ := post
  have denied : initial.machine.memory.checkSpan .read 8192 24 = false := by decide +kernel
  have same : final.machine.memory.regions = initial.machine.memory.regions := frame.1
  have noRead : final.machine.memory.checkSpan .read 8192 24 = false := by
    simpa only [Memory.checkSpan, Memory.permits, same] using denied
  simp [Memory.readBytes, Memory.readWith, noRead]

end Silmaril.Proofs.X86.ABI.SysV.WriteOnly
