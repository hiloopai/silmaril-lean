module

public import Silmaril.Machine.SQLiteSIMD.Shm.Defs
import Silmaril.Machine.SQLiteSIMD.Thms

public section
namespace Silmaril.Proofs.Machine.SQLiteSIMD.Shm
open Silmaril.Machine.MachineIR Silmaril.Machine.SQLiteSIMD Silmaril.Machine.SQLiteSIMD.Shm
open Silmaril.X86.Features hiding State Result

private theorem low (v : BitVec 128) :
    (SsePacked.ShufKind.lw.eval 0 v).setWidth 32 =
      v.extractLsb' 0 16 ++ v.extractLsb' 0 16 := by
  have a := pshuflw_lane 0 0 v (by decide)
  have b := pshuflw_lane 0 1 v (by decide)
  change (SsePacked.ShufKind.lw.eval 0 v).extractLsb' 0 16 = v.extractLsb' 0 16 at a
  change (SsePacked.ShufKind.lw.eval 0 v).extractLsb' 16 16 = v.extractLsb' 0 16 at b
  rw [BitVec.setWidth_eq_extractLsb' (by decide)]
  exact (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)).symm.trans
    (congrArg₂ (fun (x y : BitVec 16) => x ++ y) b a)

private def shuffleQ : Summary := ⟨5, .vector .xmm0 (.shuffle .lw 0) (.reg .xmm3)⟩
private def maskQ : Summary := ⟨4, .vector .xmm2 (.binary (.logic .and)) (.reg .xmm0)⟩
private def storeQ : Summary := ⟨6, .storeLow (.ofReg .r13 none 0x12) .d .xmm2⟩

private theorem store_eval (s : State) : storeQ.eval (afterMask s) = result s := by
  have val : ((afterMask s).cpu.xmm .xmm2).setWidth 32 = payload s := by
    change ((s.cpu.xmm .xmm2 &&& shuffled s).setWidth 32) = _
    rw [BitVec.setWidth_and, shuffled, low]
    rfl
  have addr : (X86.Ext.Mem.ofReg .r13 none 0x12).addr (afterMask s).cpu.core
      (next (afterMask s) 6) = s.cpu.core.read .r13 + 0x12 := by
    change s.cpu.core.read .r13 + 0#64 + 0x12 = _
    rw [BitVec.add_zero]
  have mem : (afterMask s).memory = s.memory := rfl
  simp only [storeQ, Summary.eval, Effect.compute, X86.Ext.Sz.bits, X86.Ext.Sz.bytes, val, addr, mem, result]
  cases X86.Ext.storeN s.memory (s.cpu.core.read .r13 + 0x12) 4 ((payload s).setWidth 64) <;> rfl

theorem run_mask {code : Code} {s : State} (loaded : Loaded code s) (k : Nat) :
    run (checkedStep code) (k + 3) s =
      match result s with
      | .error fault => .ok (.error fault)
      | .ok t => run (checkedStep code) k t := by
  obtain ⟨ha, i, fa⟩ := loaded s.cpu.core.rip shuffle (by simp [table])
  obtain ⟨hb, j, fb⟩ := loaded (s.cpu.core.rip + 5) mask (by simp [table])
  obtain ⟨hc, l, fc⟩ := loaded (s.cpu.core.rip + 5 + 4) store (by simp [table])
  have a := run_summary (s := s) (q := shuffleQ) ha fa (by decide +kernel) (by decide +kernel) (k + 2)
  have b := run_summary (s := afterShuffle s) (q := maskQ) hb fb (by decide +kernel) (by decide +kernel) (k + 1)
  have c := run_summary (s := afterMask s) (q := storeQ) hc fc (by decide +kernel) (by decide +kernel) k
  rw [store_eval] at c
  exact a.trans (b.trans c)

end Silmaril.Proofs.Machine.SQLiteSIMD.Shm
