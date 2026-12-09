module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Defs

@[expose] public section

/-! # Structured `block` and `if` bodies

#8605's `PrefixInverse` asks the sequence parser to read an instruction's tokens back at **every**
fuel. A folded `block` cannot satisfy that: `parseStructuredFuel?` parses its body with one less
unit of fuel. `BoundedPrefixInverse i` keeps the two fuels of production apart:

* **builder fuel**: `instructionTreeAtFuel? f J i` returns the tokens `xs` for every
  `f ≥ instructionDepth i` and every identifier context `J`;
* **parser fuel**: `parseInstructionsFuel? (fuel + 1)` reads `xs` back as `i`, whatever follows,
  for every `fuel ≥ d`, where the local bound `d` is at most `tokenNodes xs`, the production
  `syntaxNodes` summed over `xs`, which is positive.

`BlockInstr` closes #8609's `LocalStraightInstr` under `block` and `if` with an empty or numeric
result type, nested arbitrarily. `BlockFunctionsExports` is #8609's profile with such bodies.
Labels, branch targets, operand stacks and result types are not checked: this is a condition for
canonical text read-back, not scope or stack validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- Production `syntaxNodes`, summed over a token list. -/
def tokenNodes (xs : List Text.SExp) : Nat := (xs.map Wat.syntaxNodes).sum

/-- Builder and parser inverse with separate fuels; the parser needs at least `d`. -/
def BoundedPrefixInverse (i : Instr) : Prop :=
  ∃ xs d, d ≤ tokenNodes xs ∧ 0 < tokenNodes xs ∧
    (∀ f J, instructionDepth i ≤ f → instructionTreeAtFuel? f J i = some xs) ∧
    ∀ fuel rest, d ≤ fuel → Wat.parseInstructionsFuel? (fuel + 1) (xs ++ rest) =
      (Wat.parseInstructionsFuel? fuel rest).map (i :: ·)

/-- An empty or numeric block result type. -/
def BlockTypeOK (bt : BlockType) : Prop :=
  bt = .empty ∨ ∃ t, NumVal t ∧ bt = .value t

/-- #8609's instructions, closed under `block` and `if`. -/
inductive BlockInstr : Instr → Prop where
  | leaf {i : Instr} (h : LocalStraightInstr i) : BlockInstr i
  | block {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, BlockInstr j) : BlockInstr (.block bt body)
  | if_ {bt : BlockType} {l r : List Instr} (hbt : BlockTypeOK bt)
      (hl : ∀ j ∈ l, BlockInstr j) (hr : ∀ j ∈ r, BlockInstr j) : BlockInstr (.if_ bt l r)

/-- Numeric locals, a declared type in `ds`, and a `BlockInstr` body. -/
def BlockFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, BlockInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- `LocalFunctionsExports` with `BlockFunctionIn` functions. -/
def BlockFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, BlockFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
