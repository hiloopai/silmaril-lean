module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeLocalsThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreeModuleLocals

@[expose] public section

/-! # The XTrees module encoder without the locals premise

`xtreesModL_encodeModule_ok` (#8902) takes the locals premise `hloc`: each function's
declared locals encode within `localsBound`. The mixed-numeric-locals lemma
`encLocals_nums_ok_length` (#8901) discharges it. It gives at most `5 + 6 · |ls|` bytes, inside
`localsBound ls = 5 + 7 · |ls|`, provided `|ls| < 2 ^ 32`. The code-section bound `hcode` already
supplies that guard (`xModCodeBound_entry_lt`). So module encoder success needs only the three
section bounds and the encoder's opcode guard, or typing. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- The locals premise of `xtreesModL_encodeModule_ok`, from the code-section bound. -/
theorem xtreesModL_locals_of_code (fs : List (String × XFnL)) (hcode : xModCodeBound fs < 2 ^ 32) :
    ∀ p ∈ fs, ∃ lb, encLocals (p.2.locals.map .num) = .ok lb ∧
      lb.length ≤ localsBound p.2.locals :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleLocals.locals_of_code fs hcode

/-- **Module encoder success** under the section bounds and the opcode guard. -/
theorem xtreesModL_encodeModule_ok_of_bounds (fs : List (String × XFnL))
    (htype : xModTypeBound fs < 2 ^ 32) (hexport : xModExportBound fs < 2 ^ 32)
    (henc : xModEncOk fs = true) (hcode : xModCodeBound fs < 2 ^ 32) :
    ∃ bs, encodeModule? (xtreesModL fs) = .ok bs :=
  xtreesModL_encodeModule_ok fs htype hexport henc (xtreesModL_locals_of_code fs hcode) hcode

/-- The same, with the opcode guard from typing. -/
theorem xtreesModL_encodeModule_ok_of_bounds_xtypesOkL (fs : List (String × XFnL))
    (htypes : xtypesOkL fs = true)
    (htype : xModTypeBound fs < 2 ^ 32) (hexport : xModExportBound fs < 2 ^ 32)
    (hcode : xModCodeBound fs < 2 ^ 32) :
    ∃ bs, encodeModule? (xtreesModL fs) = .ok bs :=
  xtreesModL_encodeModule_ok_of_xtypesOkL fs htypes htype hexport
    (xtreesModL_locals_of_code fs hcode) hcode

end Silmaril.Wasm.Wax.Full.Decompile.Param
