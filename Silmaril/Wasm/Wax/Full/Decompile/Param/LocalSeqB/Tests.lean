module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqB.Thms

/-! # Checks: declared-local code in Wax's declarative validator

A body that writes a declared local and then reads it:
`x_2 := x_0 + x_1; return x_2 + x_0`, at `i32`, in any context with two `i32` parameters, one
`i32` declared local and result `i32`. The `+` instruction is abstract: any `i` typed
`[i32, i32] → [i32]`. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqBTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The writes-then-value body: `x_2 := x_0 ⊕ x_1`, then `x_2 ⊕ x_0`. -/
def body (i : Target.BInstr) : List Target.BInstr :=
  writesCode [(2, [.localGet 0, .localGet 1, i])] ++ [.localGet 2, .localGet 0, i]

theorem body_eq (i : Target.BInstr) :
    body i = [.localGet 0, .localGet 1, i, .localSet 2, .localGet 2, .localGet 0, i] := rfl

/-- The body is a function body of `i32` locals `x_0, x_1, x_2` returning `i32`. -/
theorem bodyB_body {C : Ctx} {i : Target.BInstr} (hl : LocalsAt C .i32 3)
    (hr : C.returns = [.i32]) (hi : ∀ C' : Ctx, C'.locals = C.locals →
      ∀ ι, InstrT C' ι i [.i32, .i32] [.i32] ι) (hs : structured i = false) (n : Nat) :
    BodyB C n (body i) := by
  have hg : ∀ k < 3, Pushes { C with labels := [C.returns] } .i32 [.localGet k] :=
    fun k hk => pushes_localGet (hl k hk) rfl
  have he : Pushes { C with labels := [C.returns] } .i32
      ([.localGet 0] ++ [.localGet 1] ++ [i]) :=
    pushes_op2 (hg 0 (by decide)) (hg 1 (by decide)) (hi _ rfl) hs
  refine bodyB_writes_then hr ?_ (pushes_op2 (hg 2 (by decide)) (hg 0 (by decide))
    (hi _ rfl) hs) n
  simp only [List.mem_singleton, forall_eq]
  exact ⟨.i32, hl 2 (by decide), he⟩

/-- After the write, `x_2` is initialized in the array that starts with only the parameters. -/
example : (writesInit #[true, true, false] [(2, [.localGet 0, .localGet 1])])[2]? = some true :=
  writesInit_written _ _ (by simp) (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqBTests
