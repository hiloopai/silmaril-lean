module

public import Silmaril.Languages.Rust.Syntax.Defs
public import Silmaril.Languages.Rust.Token.CompoundPunctuation.Defs

@[expose] public section

namespace Silmaril.Languages.Rust

inductive RangeOperatorKind where
  | exclusive
  | inclusive
  deriving DecidableEq, Repr

/-- The original grouped punctuation leaves of a range operator. -/
structure RangeOperator where
  kind : RangeOperatorKind
  leftSpan : Span
  rightSpan : Span
  middleSpan : Option Span
  rightSpacing : Spacing
  deriving DecidableEq, Repr

def RangeOperator.span (operator : RangeOperator) : Span :=
  ⟨operator.leftSpan.startByte, operator.rightSpan.endByte⟩

/-- A range with source ASTs for its written endpoints. -/
structure RangeExpr where
  start : Option Expr
  operator : RangeOperator
  stop : Option Expr

def RangeExpr.span (range : RangeExpr) : Span :=
  ⟨range.start.elim range.operator.span.startByte (·.span.startByte),
    range.stop.elim range.operator.span.endByte (·.span.endByte)⟩

mutual

/-- A tight operand with selected expression children in a parenthesis group. -/
inductive SelectedRangeGroup where
  | paren (openSpan closeSpan : Span) (inner : RangeEnabledExpr)
  | call (callee : Ident) (openSpan closeSpan : Span) (args : List RangeEnabledExpr)
      (commas : List Span)
  | qualifiedCall (callee : QualifiedPath Ty) (openSpan closeSpan : Span)
      (args : List RangeEnabledExpr) (commas : List Span)
  | methodCall (receiver : SelectedRangeGroup) (dotSpan : Span) (dotSpacing : Spacing)
      (method : Ident) (openSpan closeSpan : Span) (args : List RangeEnabledExpr) (commas : List Span)

/-- Expression-context syntax with a caller-selected range layer.
The original constructors also represent expressions that use no selected group. -/
inductive RangeEnabledExpr where
  | operand (expr : Expr)
  | range (expr : RangeExpr)
  | assign (span : Span) (lhs : Expr) (rhs : RangeEnabledExpr)
  | group (expr : SelectedRangeGroup)
  | rangeWithGroup (start : Option (Expr ⊕ SelectedRangeGroup)) (operator : RangeOperator)
      (stop : Option (Expr ⊕ SelectedRangeGroup))

end

abbrev SelectedRangeOperand := Expr ⊕ SelectedRangeGroup

def SelectedRangeGroup.span : SelectedRangeGroup → Span
  | .paren opening closing _ => ⟨opening.startByte, closing.endByte⟩
  | .call callee _ closing _ _ => ⟨callee.span.startByte, closing.endByte⟩
  | .qualifiedCall callee _ closing _ _ => ⟨callee.span.startByte, closing.endByte⟩
  | .methodCall receiver _ _ _ _ closing _ _ => ⟨receiver.span.startByte, closing.endByte⟩

def SelectedRangeOperand.span : SelectedRangeOperand → Span
  | .inl expr => expr.span
  | .inr grouped => grouped.span

def RangeEnabledExpr.span : RangeEnabledExpr → Span
  | .operand expr => expr.span
  | .range expr => expr.span
  | .assign span _ _ => span
  | .group grouped => grouped.span
  | .rangeWithGroup start operator stop =>
    ⟨start.elim operator.span.startByte (fun operand => (SelectedRangeOperand.span operand).startByte),
      stop.elim operator.span.endByte (fun operand => (SelectedRangeOperand.span operand).endByte)⟩

/-- Preserve the original range constructor when both endpoints are legacy
operands. Record a separate node when a selected group is an endpoint. -/
def RangeEnabledExpr.fromRange (start : Option SelectedRangeOperand) (operator : RangeOperator)
    (stop : Option SelectedRangeOperand) : RangeEnabledExpr :=
  match start, stop with
  | some (.inr _), _ | _, some (.inr _) => .rangeWithGroup start operator stop
  | _, _ => .range ⟨start.bind Sum.getLeft?, operator, stop.bind Sum.getLeft?⟩

/-- The expression policy chosen by the caller at this entry. -/
inductive ExprSelection where
  | legacy
  | ranges

def ExprSelection.Result : ExprSelection → Type
  | .legacy => Expr
  | .ranges => RangeEnabledExpr

end Silmaril.Languages.Rust
