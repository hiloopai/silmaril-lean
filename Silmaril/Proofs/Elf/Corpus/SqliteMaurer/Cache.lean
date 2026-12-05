module

public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Instructions
public import Silmaril.Process.Mt.MaurerSqlite.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Corpus.SqliteStateOps (sharedCacheRegion sharedCacheSlot)
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env)
open Silmaril.X86 (State Word)
open Silmaril.X86.Ext

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private theorem store_value (v : Word) : leBytes ((v.setWidth 32).setWidth 64) 4 = le 4 v := by
  simp only [leBytes, le, List.ofFn_succ, List.ofFn_zero, List.range_succ]
  change [_, _, _, _] = [_, _, _, _]
  simp only [Silmaril.Machine.LittleEndian.wordByte, Fin.val_zero, Fin.val_succ]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  all_goals
    repeat' rw [decide_eq_true (by omega : _ < _)]
    rfl

private theorem after_store_code {m m' : Memory}
    (loaded : sharedCacheRegion.LoadedIn m)
    (frame : m.WritesWithin m' (fun a => ¬ CacheOutside a)) :
    sharedCacheRegion.LoadedIn m' := by
  intro off len fits
  rw [frame.fetchBytes]
  · exact loaded off len fits
  · intro i hi
    simp only [CacheOutside, not_not]
    change 0x11730 + off + i < 0x10f70c ∨ 0x10f70c + 4 ≤ 0x11730 + off + i
    change off + len ≤ 9 at fits
    omega

theorem cache_retire {X : Env Unit} {c : Core} {m : Memory} {ra : Word}
    (ready : ∀ pc ∈ cachePCs, PlainAt X pc) (code : sharedCacheRegion.LoadedIn m)
    (pc : c.core.rip = 0x11730) (stack : stackReturn c m ra)
    (apart : ∀ i < 8, CacheOutside ((c.core.read .rsp).toNat + i))
    (writable : m.Permitted .write sharedCacheSlot 4) :
    ∃ fin m', Retires X cachePCs c m fin m' ∧
      fin.core.rip = ra ∧ fin.core.read .rsp = c.core.read .rsp + 8 ∧ fin.core.read .rax = 0 ∧
      m.writeBytes sharedCacheSlot (le 4 (c.core.read .rdi)) = some m' ∧
      m.WritesWithin m' (fun a => ¬ CacheOutside a) := by
  have len : (le 4 (c.core.read .rdi)).length = 4 := by simp [le]
  obtain ⟨m', hw⟩ : ∃ m', m.writeBytes sharedCacheSlot (le 4 (c.core.read .rdi)) = some m' := by
    exact ⟨{m with bytes := Memory.install m.bytes sharedCacheSlot (le 4 (c.core.read .rdi))},
      by simp only [Memory.writeBytes, len, show m.checkSpan .write sharedCacheSlot 4 = true from writable,
        ite_true]⟩
  have frame : m.WritesWithin m' (fun a => ¬ CacheOutside a) := by
    obtain ⟨maps, outside⟩ := Memory.writeBytes_writesOnly hw
    refine ⟨maps, fun a h => outside a ?_⟩
    rw [len]
    exact Classical.not_not.mp h
  have code' := after_store_code code frame
  let stored := atRip c 0x11736
  have store : PlainStep X c m stored m' := by
    apply listed (r := sharedCacheRegion) (off := 0) (len := 6)
      (i := canonical (.mov .d (.mem (Mem.ofRip 0xfdfd6)) .rdi))
    · exact pc.symm ▸ ready _ (by simp [cachePCs])
    · exact code
    · rw [pc]; rfl
    · rw [pc]; rfl
    · decide
    · decide
    · decide +kernel
    · decide +kernel
    · change retire (c.core.rip + 6)
        ((m.writeBytes (c.core.rip + 6 + 0 + (0xfdfd6#32).signExtend 64).toNat
          (leBytes (((c.core.read .rdi).setWidth 32).setWidth 64) 4)).map
            (fun mem => (c.core, mem))) = _
      have addr : (c.core.rip + 6 + 0 + (0xfdfd6#32).signExtend 64).toNat = sharedCacheSlot := by
        rw [pc]
        decide
      rw [addr, store_value, hw, pc]
      rfl
  let zeroed : Core :=
    ⟨{ stored.core.write .rax 0 with flags := logicFlagsN (0#32), rip := 0x11738 }, c.xmm⟩
  have zero : PlainStep X stored m' zeroed m' := by
    apply listed (r := sharedCacheRegion) (off := 6) (len := 2)
      (i := canonical (.alu .d .xor (.reg .rax) .rax))
    · exact ready 0x11736 (by simp [cachePCs])
    · exact code'
    · rfl
    · rfl
    · decide
    · decide
    · decide +kernel
    · decide +kernel
    · simp only [canonical, X86.Str9FsXN.exec, X86.Str9FsX.exec, X86.Str9Fs.exec,
        X86.Str9.exec, X86.Ext9.exec, X86.Ext8.exec, exec, aluStep, readRM, AluOp.resultN,
        AluOp.flagsN, BitVec.xor_self]
      rfl
  have stack' : stackReturn zeroed m' ra := by
    change m'.readBytes (c.core.read .rsp).toNat 8 = _
    rw [frame.readBytes (fun i hi h => h (apart i hi))]
    exact stack
  have ret : PlainStep X zeroed m' (returned zeroed ra) m' := by
    apply listed (r := sharedCacheRegion) (off := 8) (len := 1) (i := canonical .ret)
    · exact ready 0x11738 (by simp [cachePCs])
    · exact code'
    · rfl
    · rfl
    · decide
    · decide
    · decide +kernel
    · decide +kernel
    · exact ret_exec stack'
  refine ⟨returned zeroed ra, m', ?_, rfl, ?_, ?_, hw, frame⟩
  · change Retires X [0x11730, 0x11736, 0x11738] c m _ _
    rw [← pc]
    exact .cons store (.cons zero (.cons ret .nil))
  · simp [returned, zeroed, stored, atRip, State.read, State.write]
  · rfl

theorem cache_refines {X : Env Unit} {c : Core} {m : Memory} {ra : Word}
    {s : MaurerSqlite.ThreadState} {next : Bool → MaurerPGA.Thread MaurerSqlite.size Unit} {t : Nat}
    (slot : s.placement.address MaurerSqlite.sharedCache.start = sharedCacheSlot)
    (head : MaurerPGA.head s.cursor = .action (MaurerSqlite.cacheStore (c.core.read .rdi)) next)
    (ready : ∀ pc ∈ cachePCs, PlainAt X pc) (code : sharedCacheRegion.LoadedIn m)
    (pc : c.core.rip = 0x11730) (stack : stackReturn c m ra)
    (apart : ∀ i < 8, CacheOutside ((c.core.read .rsp).toNat + i))
    (writable : m.Permitted .write sharedCacheSlot 4) :
    ∃ fin m', Retires X cachePCs c m fin m' ∧
      fin.core.rip = ra ∧ fin.core.read .rsp = c.core.read .rsp + 8 ∧ fin.core.read .rax = 0 ∧
      m.WritesWithin m' (fun a => ¬ CacheOutside a) ∧
      (MaurerPGA.isa MaurerSqlite.size Unit).step t s m ()
        (.step (s.resume next true) (some [MaurerSqlite.sharedCache.event s.placement .store]) m') := by
  obtain ⟨fin, m', path, rip, rsp, rax, write, frame⟩ :=
    cache_retire ready code pc stack apart writable
  exact ⟨fin, m', path, rip, rsp, rax, frame, MaurerSqlite.cache_store_step head (slot.symm ▸ write)⟩

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer
