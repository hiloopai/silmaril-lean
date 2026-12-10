module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {app ext : Nat → Expr → Nat → Prop}

theorem infix_tiers {op p r} (h : infixInfo op = some (p,r)) :
    1 ≤ p ∧ p ≤ 9 ∧ r = (![4,7,8].contains p) := by
  unfold infixInfo at h
  split at h <;> first | contradiction | cases h <;> decide | skip
  split at h <;> cases h <;> decide

private theorem weaken {p r i x j q} (h : InfixSyntax ts app ext p r i x j) (hq : q ≤ p) :
    InfixSyntax ts app ext q r i x j := by
  cases h with
  | app hx => exact .app hx
  | ext hx => exact .ext hx
  | bin ho hp hx hy => exact .bin ho (Nat.le_trans hq hp) hx hy

-- The left accumulator is already a valid tree. If an operator follows,
-- it also fits that operator's left operand and has no right-extending leaf.
private def Ready (ts : Array Token) (app ext : Nat → Expr → Nat → Prop)
    (p : Nat) (r : Bool) (i : Nat) (x : Expr) (j : Nat) : Prop :=
  InfixSyntax ts app ext p r i x j ∧ ∀ op w a, OperatorAt ts j op w a →
    InfixSyntax ts app ext (max p (if a then w+1 else w)) false i x j

private theorem next_power {op w a op' w' a' i j}
    (h : OperatorAt ts i op w a) (h' : OperatorAt ts j op' w' a')
    (hs : w' < if a then w else w+1) : (if a' then w'+1 else w') ≤ w := by
  have he : w = w' → a = a' := by
    intro e
    rw [(infix_tiers h.2).2.2, (infix_tiers h'.2).2.2, e]
  cases a <;> cases a' <;> simp_all <;> omega

private theorem ready_binary {i x j y k p r op w a} (hx : Ready ts app ext p r i x j)
    (ho : OperatorAt ts j op w a) (hp : p ≤ w)
    (hy : Ready ts app ext (if a then w else w+1) (r && !op.val.startsWith ">=") (j+1) y k)
    (hs : InfixStop ts k (if a then w else w+1)) : Ready ts app ext p r i (binary op x y) k := by
  have hl := weaken (hx.2 _ _ _ ho) (Nat.le_max_right ..)
  refine ⟨.bin ho hp hl hy.1, fun _ _ _ ht => ?_⟩
  have hr := weaken (hy.2 _ _ _ ht) (Nat.le_max_left ..)
  exact .bin ho (by have := next_power ho ht (hs _ _ _ ht); omega) hl hr

private abbrev ExprResult (ts : Array Token) (app ext : Nat → Expr → Nat → Prop)
    (p : Nat) (r : Bool) (i : Nat) (x : Expr) (j : Nat) : Prop :=
  Ready ts app ext p r i x j ∧ InfixStop ts j p

private theorem infixTail_sound {read : Nat → Bool → P Expr}
    (hread : ∀ p r, Sound ts (read p r) (ExprResult ts app ext p r))
    {p r i x j y u} (hx : Ready ts app ext p r i x j)
    (n : Nat) (h : (infixTail read p r x n).run ⟨ts,j⟩ = .ok (y,u)) :
    u.tokens = ts ∧ ExprResult ts app ext p r i y u.index := by
  induction n generalizing j x with
  | zero => rw [infixTail] at h; cases h
  | succ n ih =>
    rw [infixTail, run_bind_ok current_run] at h
    by_cases hs : InfixStop ts j p
    · split at h
      · rename_i op he
        split at h
        · rename_i w a hf
          obtain ⟨s,ht⟩ := symbol_of_peek he
          have hw := hs ⟨s,op⟩ w a ⟨ht,hf⟩
          simp only [hw, ↓reduceIte] at h
          cases h
          exact ⟨rfl,hx,hs⟩
        · cases h; exact ⟨rfl,hx,hs⟩
      · cases h; exact ⟨rfl,hx,hs⟩
    · unfold InfixStop at hs
      simp only [Classical.not_forall, Nat.not_lt] at hs
      obtain ⟨op,w,a,ho,hp⟩ := hs
      obtain ⟨g,he⟩ := ho.1
      simp only [he,Option.getD_some,ho.2,show ¬ w < p by omega,↓reduceIte,run_bind_ok next_run] at h
      obtain ⟨z,k,⟨hz,hf⟩,h⟩ := step (hread _ _) h
      exact ih (ready_binary hx ho hp hz hf) h

end Silmaril.Proofs.Logic.Lem.Surface.Parser
