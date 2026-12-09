module

public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Keyword.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ExtremumKeyword

open Silmaril.Languages.Starlark.Functions.Builtins.ExtremumKeyword

theorem withinExact (budget : Nat) (left right : List Char) :
    within budget left right = true ↔ Within budget left right := by
  fun_induction within budget left right with
  | case1 budget right =>
    simp only [decide_eq_true_eq]
    exact ⟨.leftEmpty, by intro h; cases h <;> assumption⟩
  | case2 budget a left =>
    simp only [decide_eq_true_eq]
    exact ⟨.rightEmpty, by intro h; cases h <;> assumption⟩
  | case3 a left b right ih =>
    simp only [Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨rfl, h⟩
      exact .keep h
    · intro h
      cases h with | keep h => exact ⟨rfl, h⟩
  | case4 budget a left b right keep replace delete insert =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, keep, replace, delete, insert]
    constructor
    · rintro (((⟨rfl, h⟩ | h) | h) | h)
      · exact .keep h
      · exact .replace h
      · exact .delete h
      · exact .insert h
    · intro h
      cases h with
      | keep h => exact .inl (.inl (.inl ⟨rfl, h⟩))
      | replace h => exact .inl (.inl (.inr h))
      | delete h => exact .inl (.inr h)
      | insert h => exact .inr h

theorem lengths {budget : Nat} {left right : List Char} (script : Within budget left right) :
    left.length ≤ right.length + budget ∧ right.length ≤ left.length + budget := by
  induction script <;> simp only [List.length_nil, List.length_cons] at * <;> omega

theorem suggestionExact (name : String) :
    suggestsKey name = true ↔ ∃ edits, edits < ((fold name).length + 1) / 2 ∧
      Within edits (fold name) ['k','e','y'] := by
  unfold suggestsKey
  dsimp only
  generalize fold name = word
  have widen {budget next : Nat} (h : budget ≤ next) {a b : List Char} :
      Within budget a b → Within next a b := by
    intro script
    induction script generalizing next with
    | leftEmpty len => exact .leftEmpty (Nat.le_trans len h)
    | rightEmpty len => exact .rightEmpty (Nat.le_trans len h)
    | keep _ ih => exact .keep (ih h)
    | replace _ ih => cases next with
      | zero => omega
      | succ n => exact .replace (ih (by omega))
    | delete _ ih => cases next with
      | zero => omega
      | succ n => exact .delete (ih (by omega))
    | insert _ ih => cases next with
      | zero => omega
      | succ n => exact .insert (ih (by omega))
  split
  · rw [withinExact]
    exact ⟨fun h => ⟨1, by omega, h⟩, fun ⟨_, h, w⟩ => widen (by omega) w⟩
  split
  · rw [withinExact]
    exact ⟨fun h => ⟨2, by omega, h⟩, fun ⟨_, h, w⟩ => widen (by omega) w⟩
  constructor
  · intro h; cases h
  · rintro ⟨_, h, w⟩
    have limits := lengths w
    simp only [List.length_cons, List.length_nil] at limits
    omega

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Functions.Lowering

theorem unpackFirst (kind : ExtremumKind) (first : Value) (rest : List Value)
    (earlier suffix : List (String × Value)) (seen : Option Value) (name : String) (value : Value)
    (prior : earlier.foldlM (unpackExtremumKey kind) none = .ok seen) (unknown : name ≠ "key") :
    unpackExtremum kind ⟨first :: rest, earlier ++ (name, value) :: suffix⟩ =
      .error (.extremumUnexpectedKeyword kind name) := by
  cases rest <;> simp [unpackExtremum, bind, Except.bind, pure, Except.pure, List.foldlM_append,
    prior, List.foldlM, unpackExtremumKey, unknown] <;> rfl

theorem evaluatesCall {program : Program} {available : List DeclarationId}
    {initial delivered reached : State} {callee : Lowering.Expr} {positional : List Lowering.Expr}
    {keywords : List (String × Lowering.Expr)} {star starStar : Option Lowering.Expr}
    {values : List Value} {actual : Actual} {kind : ExtremumKind} {name : String}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.extremum kind) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual reached))
    (failure : unpackExtremum kind actual = .error (.extremumUnexpectedKeyword kind name)) :
    Evaluates program available initial (.call callee positional keywords star starStar)
      (.error (.extremumUnexpectedKeyword kind name) reached) := by
  have notKeyed : keyedExtremumArgs (.extremum kind) actual = none := by simp [keyedExtremumArgs, failure]
  exact .call operands (.expanded expansion (.builtin rfl
    (.primitive (by intro h; cases h) rfl notKeyed (.legacy rfl (.extremum (.invalid failure))))))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ExtremumKeyword
