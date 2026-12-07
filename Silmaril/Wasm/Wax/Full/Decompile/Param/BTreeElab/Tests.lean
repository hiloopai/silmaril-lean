module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms

/-! # `BTree` elaboration: the source lane's representatives, with every tree premise discharged

The source lane's representatives (`EBlock.Thms`):
* `bRight` (`x_0 - do i64 { x_1 * x_0; }`) has a block as a right operand;
* `bRep` (`(do i32 { do i32 { x_0; }; } + x_1) * x_1`) has a nested block as a left operand;
* `bBody` (`do i32 { x_0 + x_1; }`) is a bare block, so it is also elaborated in check position.

`bMerge` (`do i32 { x_0; } & (x_1 >> do i32 { x_0; })`) puts blocks under `IntCheckOp`
operators, where the elaborator merges cells. Each is elaborated from any state that satisfies the
induction's premises, at fuel `depth + 1`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElabTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Blocks under merging operators: `do i32 { x_0; } & (x_1 >> do i32 { x_0; })`. -/
def bMerge : BTree :=
  .bin .and (.blk (.local 0)) (.bin (.shr .signed) (.local 1) (.blk (.local 0)))

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i64), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hb : s.blockArgs = #[]) :
    ∃ r s', ((elabAt (configWith fr cd) 4 (bRight.wax .i64)).run env).run s = .ok (r, s') ∧
      r.info.cells = #[s.store.nodes.size] := by
  obtain ⟨_, _, h, -⟩ := elab_bTree fr cd env .i64 (BTree.shaped_wax .i64 bRight (by decide)) 3
    (by decide) s hs hds hr hb
  exact ⟨_, _, h, rfl⟩

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hb : s.blockArgs = #[]) :
    ∃ r s', ((elabAt (configWith fr cd) 5 (bRep.wax .i32)).run env).run s = .ok (r, s') ∧
      r.info.cells = #[s.store.nodes.size] := by
  obtain ⟨_, _, h, -⟩ := elab_bTree fr cd env .i32 (BTree.shaped_wax .i32 bRep (by decide)) 4
    (by decide) s hs hds hr hb
  exact ⟨_, _, h, rfl⟩

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hb : s.blockArgs = #[]) :
    ∃ r s', ((elabCheckedAt (configWith fr cd) 3 ⟨Convert.numType (.int .i32), none⟩
        (bBody.wax .i32)).run env).run s = .ok (r, s') ∧
      r.info.cells = #[s.store.nodes.size] := by
  obtain ⟨_, _, -, h, -⟩ := elab_bTree fr cd env .i32 (BTree.shaped_wax .i32 bBody (by decide)) 2
    (by decide) s hs hds hr hb
  exact ⟨_, _, h rfl, rfl⟩

example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hb : s.blockArgs = #[]) :
    ∃ r st' su, ((elabAt (configWith fr cd) 4 (bMerge.wax .i32)).run env).run s =
        .ok (r, { s with store := st', seqUninit := su }) ∧
      r.info.cells = #[s.store.nodes.size] ∧ st'.nodes.size = s.store.nodes.size + 5 ∧
      st'.get s.store.nodes.size = .valtype ⟨Convert.numType (.int .i32), none⟩ := by
  obtain ⟨st', su, h, -, hsz, hi, -⟩ := elab_bTree fr cd env .i32
    (BTree.shaped_wax .i32 bMerge (by decide)) 3 (by decide) s hs hds hr hb
  exact ⟨_, st', su, h, rfl, hsz, BTree.get_cell bMerge st' _ _ hi hsz⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElabTests
