module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWat

@[expose] public section

/-! # Proofs: every constant-tree module round-trips through canonical Core WAT

`ccode_localStraight` reads instruction membership off the tree. A constant tree's code is
`local.get k` for a parameter, `t.const b` for a constant (any `b`), and integer binary operators
for nodes. All three are `LocalStraightInstr`: a parameter read directly, the other two through
`NumStraightInstr`. The module membership is the shared `treeMod_member_of`, so the module
shape is not restated.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem ccode_localStraight {t : IntType} : ∀ c : CTree t, ∀ i ∈ c.code, LocalStraightInstr i
  | .param k => by
    intro i hi
    rcases List.mem_singleton.mp hi with rfl
    exact .localGet _
  | .lit b => by
    intro i hi
    rcases List.mem_singleton.mp hi with rfl
    exact .num (.intConst t b)
  | .bin o a b => by
    intro i hi
    simp only [CTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with (h | h) | rfl
    · exact ccode_localStraight a i h
    · exact ccode_localStraight b i h
    · exact .num (.intBinOp t o)

theorem ctreeMod_member (t : IntType) (c : CTree t) : LocalFunctionsExports (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.treeMod_member_of t c.code (ccode_localStraight c)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWat
