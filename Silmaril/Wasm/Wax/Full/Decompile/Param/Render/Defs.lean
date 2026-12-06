module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs

@[expose] public section

/-! # Rendered text of the parametric constant profile

`constText b` is the Wax source the renderer produces for `constAst b`:

```
type t_0 = fn() -> i32;
#[export = "run"]
fn f_0: t_0() -> i32 {
    <litText b>;
}
```

Here `litText b` is the decimal signed value of `b`, as `Decompile.Literal.intSpelling` gives it
at `i32`. `astPos n` and `astNeg n` are `constAst` with a non-negative literal `n` and with `-n`;
`constAst b` is one of them, depending on the sign of `b` (`constAst_eq`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `constAst` with the non-negative literal `n`. -/
def astPos (n : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.mk (.int (toString n))]) [Convert.stringAttr "export" "run"])]

/-- `constAst` with the literal `-n`. -/
def astNeg (n : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.mk (.unOp (Convert.L .neg) (Convert.mk (.int (toString n))))])
    [Convert.stringAttr "export" "run"])]

/-- The decimal text of the literal: `intSpelling` at `i32`. -/
def litText (b : BitVec 32) : String :=
  if b.toInt < 0 then "-" ++ toString (-b.toInt).toNat else toString b.toInt.toNat

/-- The rendered source of `constAst b`. -/
def constText (b : BitVec 32) : String :=
  "type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    " ++ litText b ++
    ";\n}\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param
