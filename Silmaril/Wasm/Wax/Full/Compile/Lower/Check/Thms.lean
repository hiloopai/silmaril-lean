module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Defs

@[expose] public section

/-! # Module-level checks: theorems

Equations of `Check.constant` (`constant_instruction`) on literals. The checker accepts a literal
without consulting the typing or the globals, and `-` applied to an integer or float literal is
one constant. -/

namespace Silmaril.Wasm.Wax.Full.Lower.Check

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem constant_int (t : Typing) (globals : List (String × Bool)) (s : String) (a : Annot)
    (h : Hints) : constant t globals (.mk (.int s) a h) = .ok () := rfl

theorem constant_float (t : Typing) (globals : List (String × Bool)) (s : String) (a : Annot)
    (h : Hints) : constant t globals (.mk (.float s) a h) = .ok () := rfl

theorem constant_neg_int (t : Typing) (globals : List (String × Bool)) (op : Located UnOp)
    (s : String) (a ai : Annot) (h hi : Hints) (hop : op.desc = .neg) :
    constant t globals (.mk (.unOp op (.mk (.int s) ai hi)) a h) = .ok () := by
  simp [constant, Constant.go, Constant.goDesc, hop, Instr.desc]; rfl

theorem constant_neg_float (t : Typing) (globals : List (String × Bool)) (op : Located UnOp)
    (s : String) (a ai : Annot) (h hi : Hints) (hop : op.desc = .neg) :
    constant t globals (.mk (.unOp op (.mk (.float s) ai hi)) a h) = .ok () := by
  simp [constant, Constant.go, Constant.goDesc, hop, Instr.desc]; rfl

end Silmaril.Wasm.Wax.Full.Lower.Check
