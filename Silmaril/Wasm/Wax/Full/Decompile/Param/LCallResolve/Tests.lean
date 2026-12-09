module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Thms

/-! # Checks: production resolution of the `LCall` family's bodies

`f` is an `i32` function with one declared local `x_2` that writes it and calls:
`x_2 := x_0 + f_0(x_1, 7); return x_2 + x_0`. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolveTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `x_2 := x_0 + f_0(x_1, 7); return x_2 + x_0`. -/
def f : LCFn where
  t := .i32
  nl := 1
  ws := [(2, .bin .add (.local 0) (.call 0 (.local 1) (.lit 7)))]
  e := .bin .add (.local 2) (.local 0)
  bounded := by decide

theorem callsBelow_f : f.callsBelow 1 = true := by decide

/-- The resolved body, in full: the write's code, `local.set 2`, then the value's code. -/
theorem lcBcode_f : lcBcode f =
    [.localGet 0, .localGet 1, .const (lcConst .i32 7), .call 0, .binOp (tnum .i32 .add),
      .localSet 2, .localGet 2, .localGet 0, .binOp (tnum .i32 .add)] := rfl

/-- Production resolution reads `f`'s lowered body as `lcBcode f`. -/
theorem resolves_f : ResolvesBodyC 1 3 (lcTcode f) (lcBcode f) :=
  resolvesBodyC_lcBcode f callsBelow_f

/-- Its Core image. -/
theorem toCore_f : Bridge.toCoreInstrs (lcBcode f) = .ok (lcCode f) :=
  toCore_lcBcode (by decide) f callsBelow_f

/-- **Production resolution of the one-function module**, composed with #9867's
`resolve_multiLowered`: its payload has `lcBcode f` as the body. -/
theorem resolve_f :
    (Resolve.module_ {} (multiLowered (lcFns [("run", f)]))).map (·.payload) =
      .ok (multiPayload (lcFns [("run", f)]) fun _ => lcBcode f) :=
  resolve_multiLowered _ _ fun p hp => by
    simp only [lcFns, List.map_cons, List.map_nil, List.mem_singleton] at hp
    subst hp
    exact resolvesBodyC_toM f callsBelow_f

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolveTests
