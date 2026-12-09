module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Thms

/-! # Checks: the explicit resolved body of a `KTree`

`f` is the `i32` tree `x_0 + f_0(x_1, 7)`, a recursive call to itself. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `x_0 + f_0(x_1, 7)`. -/
def c : KTree .i32 := .bin .add (.param 0) (.call 0 (.param 1) (.lit 7))

def fs : List (String × KFn) := [("run", ⟨.i32, c⟩)]

theorem callsBelow_c : c.callsBelow 1 = true := by decide

/-- The resolved body, in full. -/
theorem bcode_c : c.bcode =
    [.localGet 0, .localGet 1, .const (kIntConst .i32 7), .call 0, .binOp (tnum .i32 .add)] :=
  rfl

theorem toCore_c : Bridge.toCoreInstrs c.bcode = .ok c.code :=
  KTree.toCore_bcode (by decide) c callsBelow_c

/-- **Production resolution of the one-function module, pinned to `c.bcode`.** -/
theorem resolve_fs : Resolve.module_ {} (ktreesLowered fs) =
    .ok (multiOutput (fs.map fun p => (p.1, kmfn p.2)) fun _ => c.bcode) :=
  resolve_ktreesLowered_bcode fs (fun p hp => by
    simp only [fs, List.mem_singleton] at hp
    subst hp
    exact callsBelow_c) _ fun p hp => by
    simp only [fs, List.mem_singleton] at hp
    subst hp
    rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyTests
