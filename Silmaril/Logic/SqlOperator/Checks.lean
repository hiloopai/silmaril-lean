module

import Silmaril.Logic.SqlOperator.Thms

/-!
# SQL operator institution: checked examples

Concrete examples exercising the SQL operator signatures, morphisms,
expressions, translations and satisfaction.

## Example 1: SQLite core scalars and NOCASE collation

A small signature with `abs : Int → Int`, `length : Text → Int`, and the
`NOCASE` collation on `Text`.  A sub-signature drops `length`, and a morphism
embeds the smaller into the larger.  An expression and sentence are translated
along the embedding, and their satisfaction is checked.

## Example 2: Aggregate sum

A signature with `SUM : Int → Int` aggregate.  An observation that `SUM`
applied to `[1, 2, 3]` yields `6` is stated and shown to hold.
-/

namespace Silmaril.Logic.SqlOperator.Checks

open CategoryTheory Silmaril.Logic.Institution

/-! ### SQLite-like base sorts -/

/-- Simplified SQLite affinity sorts. -/
inductive SqlSort where
  | integer
  | real
  | text
  | blob
  deriving DecidableEq

/-! ### Example 1: core scalar + collation -/

/-- A small core signature with `abs` and `length`. -/
inductive CoreScalar : (n : ℕ) → (Fin n → SqlSort) → SqlSort → Type where
  | abs : CoreScalar 1 (fun _ => .integer) .integer
  | length : CoreScalar 1 (fun _ => .text) .integer

inductive CoreCollation : SqlSort → Type where
  | nocase : CoreCollation .text

/-- The core signature (no aggregates). -/
def coreSig : SqlOpSig SqlSort where
  Scalar := CoreScalar
  Collation := CoreCollation
  Aggregate _ _ := Empty

/-- A sub-signature with only `abs`. -/
inductive AbsScalar : (n : ℕ) → (Fin n → SqlSort) → SqlSort → Type where
  | abs : AbsScalar 1 (fun _ => .integer) .integer

/-- The abs-only signature. -/
def absSig : SqlOpSig SqlSort where
  Scalar := AbsScalar
  Collation _ := Empty
  Aggregate _ _ := Empty

/-- Embedding `absSig` into `coreSig`. -/
def embedAbs : absSig ⟶ coreSig where
  scalar
    | AbsScalar.abs => CoreScalar.abs
  collation c := c.elim
  aggregate a := a.elim

/-- An interpretation of `coreSig` using `Int` and `String`. -/
def coreInterp : Interp coreSig where
  carrier
    | .integer => Int
    | .real => Float
    | .text => String
    | .blob => ByteArray
  evalScalar
    | CoreScalar.abs, args => do
      let v ← args 0
      some (Int.natAbs v : Int)
    | CoreScalar.length, args => do
      let s ← args 0
      some (String.length s : Int)
  evalCollation
    | CoreCollation.nocase, x, y => compare (String.toLower x) (String.toLower y)
  evalAggregate a := a.elim

/-- The expression `abs(x)` in context `[integer]`. -/
def absExpr : Expr coreSig (fun _ : Fin 1 => SqlSort.integer) .integer :=
  .app CoreScalar.abs (fun _ => .var 0)

/-- The sentence "x = x" for integer variables (reflexivity, demonstrates
the equation machinery). -/
def intRefl : Sentence coreSig where
  k := 1
  ctx _ := .integer
  body := .atom (.eq (.var 0) (.var 0))

/-- Check: reflexivity is valid in every interpretation. -/
example : intRefl.valid coreInterp := by
  intro ρ
  exact ⟨ρ (0 : Fin 1), rfl, rfl⟩

/-- The reduct of `coreInterp` along `embedAbs` has the same carrier. -/
example : (coreInterp.reduct embedAbs).carrier = coreInterp.carrier := rfl

/-- The translated `abs(x)` in `coreSig` is still `abs(x)` (the embedding
maps `AbsScalar.abs` to `CoreScalar.abs`). -/
def absExprSmall : Expr absSig (fun _ : Fin 1 => SqlSort.integer) .integer :=
  .app AbsScalar.abs (fun _ => .var 0)

example : absExprSmall.translate embedAbs = absExpr := rfl

/-- An equation sentence in the small signature: "abs(x) = abs(x)". -/
def absEqSmall : Sentence absSig where
  k := 1
  ctx _ := .integer
  body := .atom (.eq absExprSmall absExprSmall)

/-- The translated sentence in `coreSig` uses `CoreScalar.abs`. -/
def absEqCore : Sentence coreSig where
  k := 1
  ctx _ := .integer
  body := .atom (.eq absExpr absExpr)

example : absEqSmall.translate embedAbs = absEqCore := rfl

/-! ### Example 2: Aggregate sum -/

inductive SumAggregate : SqlSort → SqlSort → Type where
  | sum : SumAggregate .integer .integer

def sumSig : SqlOpSig SqlSort where
  Scalar _ _ _ := Empty
  Collation _ := Empty
  Aggregate := SumAggregate

def sumInterp : Interp sumSig where
  carrier
    | .integer => Int
    | .real => Float
    | .text => String
    | .blob => ByteArray
  evalScalar f := f.elim
  evalCollation c := c.elim
  evalAggregate
    | SumAggregate.sum, vals => some (vals.foldl (· + ·) 0)

/-- Check: SUM([1, 2, 3]) = 6. -/
example : sumInterp.evalAggregate SumAggregate.sum ([1, 2, 3] : List Int) = some (6 : Int) := rfl

end Silmaril.Logic.SqlOperator.Checks
