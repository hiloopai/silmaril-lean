module

public import Silmaril.Machine.X86.Debuglink.Defs

public section

namespace Silmaril.Proofs.Machine.X86.Debuglink

open Silmaril.X86 Silmaril.X86.Debuglink
open Silmaril.Process (Memory)

theorem caller_valid (x y link : Word) :
    let m := caller x y link
    m.core.read .rdi = x ∧ m.core.read .rsi = y ∧
    Ext.Loaded m.memory m.core.rip bytes ∧ CallStack m link := by
  let m := caller x y link
  have stack : sp m = 0x8008 := rfl
  have start : m.core.rip.toNat = 0x1149 := rfl
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine Memory.readWith_eq m.memory .execute 0x1149 bytes (by rfl) ?_
    intro i hi
    have bound : i < 24 := hi
    simp only [m, caller]
    rw [Memory.install_outside _ _ _ _ (by left; omega),
        Memory.install_outside _ _ _ _ (by left; omega)]
    exact Memory.install_get _ _ _ i hi
  · change CallStack m link
    constructor
    · rw [stack]; decide
    · rw [stack]; decide
    · rfl
    · rfl
    · unfold Ext.HoldsLE
      rw [stack]
      have p : m.memory.Permitted .read 0x8008 (Ext.leBytes link 8).length := by
        rw [Ext.length_leBytes]
        rfl
      have h := Memory.readWith_eq m.memory .read 0x8008 (Ext.leBytes link 8) p
        (fun i hi => Memory.install_get _ _ _ i hi)
      rwa [Ext.length_leBytes] at h
    · rw [stack, start]; decide

end Silmaril.Proofs.Machine.X86.Debuglink
