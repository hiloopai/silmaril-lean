module

public import Silmaril.Languages.Rust.CellLowering.Thms
public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Thms
public import Silmaril.Languages.Rust.Token.Group
public import Silmaril.Languages.Rust.Token.Lex
import Silmaril.Languages.Rust.Grammar.ExprPrecedence.Thms

public section

namespace Silmaril.Proofs.Languages.Rust.CellLowering.SelectedCall

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.CellLowering Silmaril.Semantics.Rust

private theorem length_of_mapM_ok {operandList : List Expr} {locals : Locals}
    {args : List Value} (h : operandList.mapM (readOperand locals) = .ok args) :
    operandList.length = args.length := by
  induction operandList generalizing args with
  | nil => cases h; rfl
  | cons head tail ih =>
    rw [List.mapM_cons] at h
    cases first : readOperand locals head <;> cases rest : tail.mapM (readOperand locals) <;>
      rw [first, rest] at h <;> cases h
    simp [ih rest]

theorem lowerCall_eq_ok_iff {linkage : Linkage} {locals : Locals} {expr : Expr} {call : LocatedCall} :
    (lowerCall linkage locals expr).map Subtype.val = .ok call ↔ Call linkage locals expr call := by
  constructor
  · intro h
    cases found : lowerCall linkage locals expr with
    | error err => simp [found, Except.map] at h
    | ok result =>
      have eq : result.val = call := by simpa [found, Except.map] using h
      exact eq ▸ result.property
  · intro h
    cases h with
    | direct parts resolved evaluated typed =>
      have arity := congrArg List.length (action_has_signature typed)
      simp only [List.length_map] at arity
      have count := length_of_mapM_ok evaluated
      have sameArity := count.trans arity
      unfold lowerCall
      split <;> simp_all
      obtain ⟨rfl, rfl⟩ := parts
      repeat' (split <;> simp_all <;> subst_vars)
      rfl

private theorem legacy_of_selected_operand {eofByte fuel : Nat} {trees rest : List TokenTree}
    {result : RangeEnabledExpr} (selected : SelectedExprPrefix eofByte fuel trees result rest) :
    ∀ expr, result = .operand expr → Parser.expressionPrefix .legacy fuel eofByte trees = .ok (expr, rest) := by
  rw [Parser.expressionPrefix_legacy]
  cases selected with
  | operand _ tight _ noAssign =>
    intro _ eq
    cases eq
    cases tight with
    | legacy _ tight => exact localLetInitPrefix_of_precedence (.stop tight noAssign)
  | group => intro _ eq; cases eq
  | assign => intro _ eq; cases eq
  | range =>
    intro _ eq
    unfold RangeEnabledExpr.fromRange at eq
    split at eq <;> cases eq

theorem selectedBareCall_lower {source : String} {stream : TokenStream} {fuel : Nat}
    {rest : List TokenTree} {span : Span} {name : Ident} {operands : List Expr}
    {linkage : Linkage} {locals : Locals} {binding : Binding} {args : List Value}
    {action : RustBelt.Action}
    (grouped : (lex source).bind group = .ok stream)
    (selected : SelectedExprPrefix stream.eofByte fuel stream.trees
      (.operand (.call span (.path name.span name []) operands)) rest)
    (resolved : linkage.resolve locals name = .ok binding)
    (evaluated : operands.mapM (readOperand locals) = .ok args)
    (typed : binding.primitive.action args = some action) :
    let expr := Expr.call span (.path name.span name []) operands
    (do let input ← (lex source).bind group
        Parser.expressionPrefix .ranges fuel input.eofByte input.trees) = .ok (.operand expr, rest) ∧
    Parser.expressionPrefix .legacy fuel stream.eofByte stream.trees = .ok (expr, rest) ∧
    (lowerCall linkage locals expr).map Subtype.val = .ok ⟨span, binding, args, action⟩ := by
  refine ⟨?_, ?_, lowerCall_eq_ok_iff.mpr (.direct rfl resolved evaluated typed)⟩
  · rw [grouped]; exact expressionPrefix_ranges_of_derivation selected
  · exact legacy_of_selected_operand selected _ rfl

end Silmaril.Proofs.Languages.Rust.CellLowering.SelectedCall
