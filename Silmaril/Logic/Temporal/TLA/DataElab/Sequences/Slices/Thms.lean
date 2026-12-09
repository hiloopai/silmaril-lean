module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.DataElab.Sequences.Slices

/-! Evaluation equations for the expanded pinned `Len`, `\o`, `SubSeq`,
`Append`, `Head` and `Tail` bodies.

Each operand copy only has to denote its value under every witness
assignment, so the equations apply to nested expansions such as
`SubSeq(s \o t, m, n)`. Out-of-domain behavior is that of the bodies
themselves under the caller's fixed tagged policies. -/

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

variable (policy : Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u})

/-- A pinned Naturals call evaluates its arguments and applies the tagged primitive. -/
theorem eval_numeric (unit : Nat) (op : NumericPrimitive) (found) (args : List Expr)
    (w : Nat → Value.{u}) :
    eval policy collection valuation (numeric unit op found args) w =
      (policy.primitive op).apply (args.map (eval policy collection valuation · w)) :=
  SliceProofs.eval_numeric policy collection valuation unit op found args w

/-- The expanded `Len` is the reference choice `Value.lenChoice` of its operand. -/
theorem eval_lenTerm (slot : Nat) {s : Expr} {v : Value.{u}}
    (hs : Denotes policy collection valuation s v) (w : Nat → Value.{u}) :
    eval policy collection valuation (lenTerm slot s) w =
      Value.lenChoice policy.numeric policy.choice v :=
  SliceProofs.eval_lenTerm policy collection valuation slot hs w

/-- The expanded `s \o t` is the pinned body at the operands' integer `Len` choices. -/
theorem eval_concatTerm {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr} {s t : Value.{u}}
    {la lb : Int}
    (h₁ : Denotes policy collection valuation s₁ s) (h₂ : Denotes policy collection valuation s₂ s)
    (h₃ : Denotes policy collection valuation s₃ s) (h₄ : Denotes policy collection valuation s₄ s)
    (k₁ : Denotes policy collection valuation t₁ t) (k₂ : Denotes policy collection valuation t₂ t)
    (ls : Value.lenChoice policy.numeric policy.choice s = .integer la)
    (lt : Value.lenChoice policy.numeric policy.choice t = .integer lb) (w : Nat → Value.{u}) :
    eval policy collection valuation (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄) w =
      Value.concatBody policy.numeric s t la lb :=
  SliceProofs.eval_concatTerm policy collection valuation h₁ h₂ h₃ h₄ k₁ k₂ ls lt w

/-- On tuple operands the expanded `\o` is the tuple of the appended lists. -/
theorem denotes_concatTerm_tuple {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr}
    {xs ys : List Value.{u}}
    (h₁ : Denotes policy collection valuation s₁ (.tuple xs))
    (h₂ : Denotes policy collection valuation s₂ (.tuple xs))
    (h₃ : Denotes policy collection valuation s₃ (.tuple xs))
    (h₄ : Denotes policy collection valuation s₄ (.tuple xs))
    (k₁ : Denotes policy collection valuation t₁ (.tuple ys))
    (k₂ : Denotes policy collection valuation t₂ (.tuple ys)) :
    Denotes policy collection valuation (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄)
      (.tuple (xs ++ ys)) := fun w => by
  rw [eval_concatTerm policy collection valuation h₁ h₂ h₃ h₄ k₁ k₂ (Value.lenChoice_tuple _ _ xs)
    (Value.lenChoice_tuple _ _ ys), Value.concatBody_tuple]

/-- The expanded `SubSeq` is `Value.subSeq` for every first operand and integer bounds. -/
theorem eval_subSeqTerm {key : Nat} {s m₁ n m₂ : Expr} {v : Value.{u}} {m k : Int}
    (hs : Denotes policy collection valuation s v)
    (hm₁ : Denotes policy collection valuation m₁ (.integer m))
    (hn : Denotes policy collection valuation n (.integer k))
    (hm₂ : Denotes policy collection valuation m₂ (.integer m)) (w : Nat → Value.{u}) :
    eval policy collection valuation (subSeqTerm key s m₁ n m₂) w = Value.subSeq policy.numeric v m k :=
  SliceProofs.eval_subSeqTerm policy collection valuation hs hm₁ hn hm₂ w

theorem denotes_subSeqTerm {key : Nat} {s m₁ n m₂ : Expr} {v : Value.{u}} {m k : Int}
    (hs : Denotes policy collection valuation s v)
    (hm₁ : Denotes policy collection valuation m₁ (.integer m))
    (hn : Denotes policy collection valuation n (.integer k))
    (hm₂ : Denotes policy collection valuation m₂ (.integer m)) :
    Denotes policy collection valuation (subSeqTerm key s m₁ n m₂) (Value.subSeq policy.numeric v m k) :=
  eval_subSeqTerm policy collection valuation hs hm₁ hn hm₂

/-! ### Mixed profile: `Append`, `Head` and `Tail` -/

/-- A one-element tuple constructor denotes the tuple of its element's value. -/
theorem denotes_singleton {e : Expr} {v : Value.{u}} (he : Denotes policy collection valuation e v) :
    Denotes policy collection valuation (.tuple rfl [e]) (.tuple [v]) := fun w => by
  change Value.tuple [eval policy collection valuation e w] = _
  rw [he w]

/-- On a tuple operand the expanded `Append(s, e)` is the tuple with `e`'s value appended. -/
theorem denotes_appendTerm_tuple {key a b c d : Nat} {s₁ e₁ s₂ s₃ e₂ s₄ : Expr}
    {xs : List Value.{u}} {v : Value.{u}}
    (h₁ : Denotes policy collection valuation s₁ (.tuple xs))
    (h₂ : Denotes policy collection valuation s₂ (.tuple xs))
    (h₃ : Denotes policy collection valuation s₃ (.tuple xs))
    (h₄ : Denotes policy collection valuation s₄ (.tuple xs))
    (k₁ : Denotes policy collection valuation e₁ v) (k₂ : Denotes policy collection valuation e₂ v) :
    Denotes policy collection valuation (appendTerm key a b c d s₁ e₁ s₂ s₃ e₂ s₄)
      (.tuple (xs ++ [v])) :=
  denotes_concatTerm_tuple policy collection valuation h₁ h₂ h₃ h₄
    (denotes_singleton policy collection valuation k₁) (denotes_singleton policy collection valuation k₂)

/-- The expanded `Head(s)` is the reference application `s[1]` for every operand. -/
theorem eval_headTerm {s : Expr} {v : Value.{u}} (hs : Denotes policy collection valuation s v)
    (w : Nat → Value.{u}) :
    eval policy collection valuation (headTerm s) w = Value.apply policy.numeric v (.integer 1) :=
  SliceProofs.eval_headTerm policy collection valuation hs w

theorem denotes_headTerm_cons {s : Expr} {x : Value.{u}} {xs : List Value.{u}}
    (hs : Denotes policy collection valuation s (.tuple (x :: xs))) :
    Denotes policy collection valuation (headTerm s) x := fun w => by
  rw [eval_headTerm policy collection valuation hs, Value.apply_tuple_of_mem _ _ le_rfl (by simp; omega)]; rfl

/-- `Head(<< >>)` reads key `1` outside the domain: the fixed application policy. -/
theorem denotes_headTerm_empty {s : Expr} (hs : Denotes policy collection valuation s (.tuple [])) :
    Denotes policy collection valuation (headTerm s) (policy.numeric .apply [.tuple [], .integer 1]) :=
  fun w => by rw [eval_headTerm policy collection valuation hs, Value.apply_tuple_of_not_mem _ _ (by simp)]

/-- The expanded `Tail` arm is `Value.tailBody` at the operand's integer `Len` choice. -/
theorem eval_tailArmTerm {key slot : Nat} {s₂ s₃ : Expr} {v : Value.{u}} {n : Int}
    (h₂ : Denotes policy collection valuation s₂ v) (h₃ : Denotes policy collection valuation s₃ v)
    (len : Value.lenChoice policy.numeric policy.choice v = .integer n) (w : Nat → Value.{u}) :
    eval policy collection valuation (tailArmTerm key slot s₂ s₃) w = Value.tailBody policy.numeric v n :=
  SliceProofs.eval_tailArmTerm policy collection valuation h₂ h₃ len w

open Classical in
/-- The expanded `Tail` CASE has no OTHER: `<< >>` takes the model's no-witness
choice, and every other operand takes the arm. -/
theorem eval_tailTerm {key slot : Nat} {s₁ s₂ s₃ : Expr} {v : Value.{u}}
    (h₁ : Denotes policy collection valuation s₁ v) (w : Nat → Value.{u}) :
    eval policy collection valuation (tailTerm key slot s₁ s₂ s₃) w =
      if v = .tuple [] then policy.choice.noWitness
      else eval policy collection valuation (tailArmTerm key slot s₂ s₃) w :=
  SliceProofs.eval_tailTerm policy collection valuation h₁ w

theorem denotes_tailTerm_empty {key slot : Nat} {s₁ s₂ s₃ : Expr}
    (h₁ : Denotes policy collection valuation s₁ (.tuple [])) :
    Denotes policy collection valuation (tailTerm key slot s₁ s₂ s₃) policy.choice.noWitness :=
  fun w => by rw [eval_tailTerm policy collection valuation h₁, ite_eq_left rfl]

/-- On a nonempty tuple the expanded `Tail` drops the first element. -/
theorem denotes_tailTerm_cons {key slot : Nat} {s₁ s₂ s₃ : Expr} {x : Value.{u}} {xs : List Value.{u}}
    (h₁ : Denotes policy collection valuation s₁ (.tuple (x :: xs)))
    (h₂ : Denotes policy collection valuation s₂ (.tuple (x :: xs)))
    (h₃ : Denotes policy collection valuation s₃ (.tuple (x :: xs))) :
    Denotes policy collection valuation (tailTerm key slot s₁ s₂ s₃) (.tuple xs) := fun w => by
  rw [eval_tailTerm policy collection valuation h₁,
    ite_eq_right (fun h => List.cons_ne_nil x xs (Value.tuple_injective h)),
    eval_tailArmTerm policy collection valuation h₂ h₃ (Value.lenChoice_tuple _ _ _), Value.tailBody_cons]

end Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices
