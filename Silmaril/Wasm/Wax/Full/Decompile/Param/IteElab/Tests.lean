module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteElab.Thms

/-! # Result-valued `if` elaboration: representatives, with every tree premise discharged

Both trees are given as decompiler-shaped Wax, with `BTree.wax .i32` subtrees:
* `if x_0 { x_1 } else { x_0 + x_1 }` in synthesis position, at fuel 3. Its result cell is the
  one after the condition's, and it makes 5 cells;
* `if x_0 & x_1 { do i32 { x_1; } } else { x_0 }` in check position, at fuel 5, which is one more
  level. The condition merges and the then-branch is a block. It makes 6 cells. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteElabTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The decompiler's spelling of `if c { a } else { b }` over `.i32` trees. -/
abbrev iteWax (c a b : BTree) : Instr Loc :=
  Convert.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ (c.wax .i32)
    (Convert.L [a.wax .i32]) (some (Convert.L [b.wax .i32])))

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hb : s.blockArgs = #[]) :
    ∃ r st', ((elabAt (configWith fr cd) 3
        (iteWax (.local 0) (.local 1) (.bin .add (.local 0) (.local 1)))).run env).run s =
        .ok (r, { s with store := st', seqUninit := s.uninit }) ∧
      r.info.cells = #[s.store.nodes.size + 1] ∧ st'.nodes.size = s.store.nodes.size + 5 := by
  obtain ⟨st', h, -, hsz, -⟩ := elab_ite_bTree fr cd env
    (BTree.shaped_wax .i32 (.local 0) rfl) (BTree.shaped_wax .i32 (.local 1) rfl)
    (BTree.shaped_wax .i32 (.bin .add (.local 0) (.local 1)) rfl) _ _ _ _ 2 (by decide) s hs hds
    hr hb
  exact ⟨_, st', h, rfl, hsz⟩

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hb : s.blockArgs = #[]) :
    ∃ r st', ((elabCheckedAt (configWith fr cd) 5 ⟨Convert.numType (.int .i32), none⟩
        (iteWax (.bin .and (.local 0) (.local 1)) (.blk (.local 1)) (.local 0))).run env).run s =
        .ok (r, { s with store := st', seqUninit := s.uninit }) ∧
      r.info.cells = #[s.store.nodes.size + 2] ∧ st'.nodes.size = s.store.nodes.size + 6 := by
  obtain ⟨st', -, h, hsz, -⟩ := elab_ite_bTree fr cd env
    (BTree.shaped_wax .i32 (.bin .and (.local 0) (.local 1)) rfl)
    (BTree.shaped_wax .i32 (.blk (.local 1)) rfl) (BTree.shaped_wax .i32 (.local 0) rfl)
    _ _ _ _ 3 (by decide) s hs hds hr hb
  exact ⟨_, st', h, rfl, hsz⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteElabTests
