module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxText

/-! # The exact rendering of every lowered constant tree by Wax's production renderer

* **A constant's line** (`constLine`): `Wat.instrLines 1 (.const (tconst t b))` is the single
  line `bodyLine`, the constant's `plain` text `t.const s` with `s = Literal.intSpelling b`. This
  holds for every `b`. The production layout splits the text at spaces outside groups and refills
  it within the margin. The spelling is digits after an optional `-`, at most 21 characters, so
  both items stay on one line.
* **The signed spelling** (`intSpelling_chars`): nonempty, digits after an optional `-`.
* **The body layout** (`instrsLines_cbody`): one `bodyLine` per body instruction.
* **The exact rendering** (`renderModule_ctreeLowered_eq`):
  `Wat.renderModule .plain (ctreeLowered t c) = .ok (ctreeWaxText t c)`, for every integer type
  and every constant tree. There are no hypotheses.

`ctreeLowered t c` is the existing lowering **model** (`CTreeResolve`); no lowering theorem is
claimed. This is Wax's own identifier-form text, not canonical Core WAT, and no lexing or parsing
of it is claimed here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A constant's line: its `plain` text on one line, for both types and every bit pattern. -/
theorem constLine (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Wat.instrLines 1 (.const (tconst t b)) = .ok [bodyLine (.const (tconst t b))] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.const_line t b

/-- The signed decimal spelling of every bit pattern is a nonempty run of digits after an
optional `-`. The constant line and the lexer both use this fact. -/
theorem intSpelling_chars {N : Nat} (b : BitVec N) :
    (Literal.intSpelling b).toList ≠ [] ∧
      ∀ c ∈ (Literal.intSpelling b).toList, c.isDigit = true ∨ c = '-' :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.spelling_ne b,
    Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.spelling_chars b⟩

/-- **The body layout**: one `bodyLine` per instruction. -/
theorem instrsLines_cbody {t : Silmaril.Wasm.IntType} (c : CTree t) :
    Wat.instrsLines 1 c.tcode = .ok (c.tcode.map bodyLine) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.body_lines c

/-- **The exact rendering** of every lowered constant tree by Wax's production renderer. -/
theorem renderModule_ctreeLowered_eq (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Wat.renderModule .plain (ctreeLowered t c) = .ok (ctreeWaxText t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.renderModule_ctree_eq t c

end Silmaril.Wasm.Wax.Full.Decompile.Param
