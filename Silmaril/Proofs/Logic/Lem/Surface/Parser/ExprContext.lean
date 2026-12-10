module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private def FieldFirst (k : Kind) : Bool :=
  k matches .name _ | .literal _ | .nvar _ | .backend _ | .sym "(" | .sym "["
    | .sym "[|" | .sym "{" | .sym "<|" | .sym "begin" | .sym "match" | .sym "function" | .sym "do"

private def RightFirst (k : Kind) : Bool :=
  k matches .sym "forall" | .sym "exists" | .sym "if" | .sym "fun" | .sym "let"

private theorem fieldStart_eq : Reads fieldStart ts i (FieldFirst (here ts i)) i := by
  simp only [Reads,fieldStart,run_bind_ok peek_run,FieldFirst,here]; rfl

private theorem rightStart_eq : Reads rightStart ts i (RightFirst (here ts i)) i := by
  simp only [Reads,rightStart,run_bind_ok peek_run,RightFirst,here]; rfl

private def First (l : ExprLevel) (k : Kind) : Prop :=
  match l with
  | .op _ r => FieldFirst k ∨ (r = true ∧ RightFirst k)
  | .right => RightFirst k
  | _ => FieldFirst k

private theorem expr_first {l x} (h : ExprSyntax ts l i x j) : First l (here ts i) := by
  induction h using ExprSyntax.rec
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ => True)
    (motive_8 := fun _ _ _ _ => True)
    (motive_9 := fun _ _ _ _ => True)
    (motive_10 := fun _ _ _ _ => True)
    (motive_11 := fun _ _ _ _ => True)
    (motive_12 := fun p r i _ _ _ => First (.op p r) (here ts i))
    (motive_13 := fun _ _ _ _ => True)
    (motive_14 := fun _ _ _ _ => True) with
  | ident hp => rcases name_first hp.choose_spec.1 with ⟨_,he⟩ | he <;> rw [he] <;> rfl
  | collection hl | comp hl | quant hl => rw [here_at hl]; split <;> rfl
  | literal ht | backend ht | nvar ht | unit ht | paren ht | block ht | typed ht | tuple ht | vector ht
  | setComp ht | record ht | update ht | cases ht | function ht | doBlock ht | ite ht | lambda ht | letIn ht =>
    rw [here_at ht]; rfl
  | _ =>
    intros
    first | trivial | assumption | exact .inl (by assumption) | exact .inr ⟨rfl,by assumption⟩
          | rename_i ht _
            exact .inl (ht.resolve_right (by simp))

private theorem first_nonop {k} (h : FieldFirst k ∨ RightFirst k) : NonOp k := by
  rintro op rfl
  rcases h with h | h <;> simp only [FieldFirst,RightFirst] at h <;>
    split at h <;> first | contradiction | rename_i he; cases he; decide

private theorem field_not_right {k} (hf : FieldFirst k) : RightFirst k = false := by
  unfold RightFirst
  split <;> first | rfl | contradiction

private theorem expr_excludes {p r x op} (h : ExprSyntax ts (.op p r) i x j)
    (hf : FieldFirst (.sym op) = false) (hr : RightFirst (.sym op) = false) : ¬ SymbolAt ts i op := by
  intro ht
  have hh := expr_first h
  simp [First, here_at ht.choose_spec,hf,hr] at hh

private abbrev FieldEnd (ts : Array Token) (i : Nat) :=
  i < ts.size ∧ ¬ SymbolAt ts i "." ∧ ¬ SymbolAt ts i ".["

private theorem application_end (h : ApplicationEnd ts i) : FieldEnd ts i ∧ FieldFirst (here ts i) = false := by
  refine ⟨⟨delimited_bound h,delimited_exclude h (by simp [applicationContinuations]),delimited_exclude h (by simp [applicationContinuations])⟩,?_⟩
  rcases h with ⟨_,ht⟩ | ⟨op,⟨_,ht⟩,hne⟩
  · rw [here_at ht]; rfl
  · simp [applicationContinuations] at hne
    simp [here_at ht,FieldFirst,hne]

private theorem operator_end {op w r} (h : OperatorAt ts i op w r) : ApplicationEnd ts i := by
  refine .inr ⟨_,⟨_,h.1⟩,?_⟩
  have hi := h.2
  simp only [applicationContinuations,List.mem_cons,List.not_mem_nil,or_false]
  rintro (e|e|e|e|e|e|e|e|e|e|e) <;> rw [e] at hi <;> contradiction

theorem expr_end_symbol {s} (ht : SymbolAt ts j s)
    (hf : s ∉ applicationContinuations)
    (hi : infixInfo s = none) : ExprEnd ts j := by
  refine ⟨.inr ⟨_,ht,hf⟩, fun _ _ _ h => ?_⟩
  have he := Kind.sym.inj ((here_at h.1).symm.trans (here_at ht.choose_spec))
  have hh := h.2
  rw [he,hi] at hh
  cases hh

theorem expr_end_eof {s} (ht : At ts j .eof s) : ExprEnd ts j :=
  ⟨.inl ⟨s,ht⟩, fun _ _ _ h => (excludes ht (by simp) ⟨_,h.1⟩).elim⟩

private abbrev NestedExpr (ts : Array Token) (read : ReadExpr) (n : Nat) :=
  ∀ p r i x j, ExprSyntax ts (.op p r) i x j → j-i ≤ n → ∀ a, (r = true → a = true) →
    ApplicationEnd ts j → InfixStop ts j p → (r = true → InfixStop ts j 1) → Reads (read p a) ts i x j

private theorem full_read {read n x} (ih : NestedExpr ts read n) (h : ExprSyntax ts .full i x j)
    (hn : j-i ≤ n) (hf : ExprEnd ts j) : Reads (read 1 true) ts i x j :=
  ih _ _ _ _ _ h hn true id hf.1 hf.2 (fun _ => hf.2)

end Silmaril.Proofs.Logic.Lem.Surface.Parser
