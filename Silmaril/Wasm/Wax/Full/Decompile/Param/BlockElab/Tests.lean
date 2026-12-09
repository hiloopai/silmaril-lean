module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs

/-! # Value-typed blocks: `BTree` representatives with every premise discharged

`do i64 { x_1 * x_0; }` is `BTree.wax` of `.blk (.bin .mul (.local 1) (.local 0))`. Its body is
the rotation-free operator tree `x_1 * x_0` of depth 1, so it elaborates at fuel `3` in synthesis
and in check position. The nested `do i64 { do i64 { x_1 * x_0; } }` elaborates at fuel `4`. Each
holds from any state whose parameters are typed `i64`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElabTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The body tree `x_1 * x_0`. -/
abbrev mulTree : OpTree := .bin .mul (.param 1) (.param 0)

theorem mulTree_shaped : mulTree.Shaped mulTree.wax :=
  OpTree.shaped_wax mulTree (by simp [OpTree.NoRot])

/-- `BTree.wax` of the representative is the block around the operator tree's Wax. -/
example : (BTree.blk (.bin .mul (.local 1) (.local 0))).wax .i64 =
    Convert.mk (.block none ⟨[], [Convert.numType (.int .i64)]⟩ (Convert.L [mulTree.wax])) := rfl

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i64), none⟩) (hds : StoreDesc s.store) :
    ∃ r s', ((elabAt (configWith fr cd) 3
        ((BTree.blk (.bin .mul (.local 1) (.local 0))).wax .i64)).run env).run s = .ok (r, s') ∧
      r.info.cells = #[s.store.nodes.size] := by
  obtain ⟨_, h, -⟩ := elabAt_block_shaped fr cd env .i64 mulTree_shaped 1
    (by simp [OpTree.depth]) (Convert.L [mulTree.wax]) rfl _ _ s hs hds
  exact ⟨_, _, h, rfl⟩

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i64), none⟩) (hds : StoreDesc s.store) :
    ∃ r s', ((elabCheckedAt (configWith fr cd) 3 ⟨Convert.numType (.int .i64), none⟩
        ((BTree.blk (.bin .mul (.local 1) (.local 0))).wax .i64)).run env).run s = .ok (r, s') ∧
      r.info.cells = #[s.store.nodes.size] := by
  obtain ⟨_, h, -⟩ := elabCheckedAt_block_shaped fr cd env .i64 mulTree_shaped 1
    (by simp [OpTree.depth]) (Convert.L [mulTree.wax]) rfl _ _ s hs hds
  exact ⟨_, _, h, rfl⟩

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i64), none⟩) (hds : StoreDesc s.store) :
    ∃ r s', ((elabAt (configWith fr cd) 4
        ((BTree.blk (.blk (.bin .mul (.local 1) (.local 0)))).wax .i64)).run env).run s =
        .ok (r, s') ∧
      r.info.cells = #[s.store.nodes.size] := by
  obtain ⟨_, h, -⟩ := elabAt_block_nested_shaped fr cd env .i64 mulTree_shaped 1
    (by simp [OpTree.depth]) (Convert.L [mulTree.wax]) rfl _ _
    (Convert.L [(BTree.blk (.bin .mul (.local 1) (.local 0))).wax .i64]) rfl _ _ s hs hds
  exact ⟨_, _, h, rfl⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElabTests
