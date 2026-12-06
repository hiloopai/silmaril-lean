module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwEncode.Thms

@[expose] public section

/-! # The parameter-write subprofile from its encoder bytes, under the `u32` bound

This composes encoder success under the explicit framing bound (`pwMod_encodeModule_ok`,
`PwEncode`) with the byte entry (`decompileBytes_pwMod_of_encoded`, `PwBytes`). For every
`pwMod t ws e` with `pwBound ws e + 8 < 2 ^ 32`, the production encoder writes some bytes, and
production `decompileBytes` on them returns the expected AST.

Scope: bytes the production encoder writes for this subprofile. It says nothing about
arbitrary input bytes, source lowering, or semantic equivalence. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Bounded encoder → byte decompile**, for the whole subprofile. -/
theorem pwMod_encode_decompileBytes (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree))
    (e : OpTree) (hbound : pwBound ws e + 8 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t ws e)]) := by
  obtain ⟨bs, h⟩ := pwMod_encodeModule_ok t ws e hbound
  exact ⟨bs, h, decompileBytes_pwMod_of_encoded h⟩

/-- The empty-writes case, under the tree bound alone. -/
theorem pwMod_encode_decompileBytes_nil (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t [] e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t [] e)]) :=
  pwMod_encode_decompileBytes t [] e (by rw [pwBound_nil]; exact hsize)

end Silmaril.Wasm.Wax.Full.Decompile.Param
