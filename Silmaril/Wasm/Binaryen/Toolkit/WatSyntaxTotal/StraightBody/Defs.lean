module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.I64Function.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatParse

@[expose] public section

/-! # Straight-line function bodies

`PrefixInverse i` is the reusable per-instruction condition for multi-instruction bodies: `i` is a
leaf, its canonical tokens `xs` are non-empty, and the production sequence parser
`parseInstructionsFuel?` reads `xs` back as `i` whatever tokens follow. A body of such
instructions is read back from its flattened canonical tokens.

`NumStraightInstr` is the numeric instance: every `i32`/`i64`/`f32`/`f64` constant and every
`intBinOp`/`floatBinOp`. `StraightFunctionIn` admits a function with no locals, a parameterless
declared type and such a body; `StraightFunctionsExports` is #8599's `NumFunctionsExports` with
these functions. Operand stacks and result types are not checked: this is a condition for
canonical text read-back, not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- `i`'s canonical tokens are non-empty and read back by the sequence parser as a prefix. -/
def PrefixInverse (i : Instr) : Prop :=
  Leaf i ∧ ∃ xs, xs ≠ [] ∧ instructionSyntax? i = some xs ∧
    ∀ fuel rest, Wat.parseInstructionsFuel? (fuel + 1) (xs ++ rest) =
      (Wat.parseInstructionsFuel? fuel rest).map (i :: ·)

/-- Numeric constants and binary operators. -/
inductive NumStraightInstr : Instr → Prop where
  | intConst (t : IntType) (b : BitVec t.width) : NumStraightInstr (.intConst t b)
  | floatConst (t : FloatType) (b : BitVec t.width) : NumStraightInstr (.floatConst t b)
  | intBinOp (t : IntType) (op : IntBinOp) : NumStraightInstr (.intBinOp t op)
  | floatBinOp (t : FloatType) (op : FloatBinOp) : NumStraightInstr (.floatBinOp t op)

/-- No locals, a parameterless declared type in `ds`, and a `NumStraightInstr` body. -/
def StraightFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  f.locals = [] ∧ (∀ i ∈ f.body, NumStraightInstr i) ∧ ∃ rs, ds[f.type.toNat]? = some ([], rs)

/-- `NumFunctionsExports` with `StraightFunctionIn` functions. -/
def StraightFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, StraightFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
