module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Thms

@[expose] public section

/-! # Kernel checks for `STree` elaboration

A representative with an `if` as another `if`'s condition, an `if` inside a block inside a
branch, and a rotation. The induction applies to its decompiled Wax at its exact depth. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElabTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `if (if x_0 => i32 { x_1 } else { x_0 }) => i32 { do i32 { if x_1 => … } } else
{ x_0.rotl(x_1) }`. -/
def stRep : STree :=
  .ite (.ite (.local 0) (.local 1) (.local 0))
    (.blk (.ite (.local 1) (.local 0) (.local 1)))
    (.bin .rotl (.local 0) (.local 1))

example : stRep.elabDepth = 5 := by decide
example : stRep.cells = 4 + 1 + 5 + 2 := by decide
example : stRep.isNest = true := rfl

/-- The induction at the representative's own depth, in both positions. -/
example (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hba : s.blockArgs = #[]) :
    STreeRuns (elabAt (configWith fr cd) 6 stRep.wax) env s
        (stRep.typedAt stRep.wax s.store.nodes.size) 12 ∧
      STreeRuns (elabCheckedAt (configWith fr cd) 6 ⟨Convert.numType (.int .i32), none⟩
          stRep.wax) env s (stRep.typedAt stRep.wax s.store.nodes.size) 12 := by
  obtain ⟨h1, h2⟩ := elab_sTree fr cd env (STree.shaped_wax stRep) 5 (by decide) s hs hds hr hba
  exact ⟨h1, h2 rfl⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElabTests
