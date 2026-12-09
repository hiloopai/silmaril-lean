module

public import Silmaril.Logic.Temporal.TLA.DataElab.StringSequences.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Strings.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.DataElab.StringSequences

/-! # Pinned `Len`, `\o` and `SubSeq` on decoded strings

The general equations are those of `Sequences.Slices`, over this profile's
signature. On decoded string operands they specialize to the string laws of
`Data.Tagged.Strings`: `Len` is the character count, `\o` is concatenation
and an in-domain `SubSeq` is the decoded substring, so `STRING = Seq(Char)` is
closed under both. These are values of the book's model, where a string is a
tuple of characters (§16.1.10). Out-of-domain behavior is that of the pinned
bodies under the caller's fixed tagged policies. -/

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.StringSequences

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy CollectionPolicy)

universe u

variable (policy : Policy.{u}) (collection : CollectionPolicy.{u}) (repertoire : Repertoire)
  (valuation : Valuation Value.{u})

/-- `STRING` denotes `Seq(Char)` over the repertoire. -/
theorem eval_stringSet (w : Nat → Value.{u}) :
    eval policy collection repertoire valuation stringSet w = .set (SetData.strings repertoire) :=
  StringSequenceProofs.eval_stringSet policy collection repertoire valuation w

/-- A string literal denotes its decoded string. -/
theorem denotes_string (s : String) :
    Denotes policy collection repertoire valuation (.string rfl s) (Value.string s) := fun _ => rfl

/-- A pinned Naturals call evaluates its arguments and applies the tagged primitive. -/
theorem eval_numeric (unit : Nat) (op : NumericPrimitive) (found) (args : List Expr)
    (w : Nat → Value.{u}) :
    eval policy collection repertoire valuation (numeric unit op found args) w =
      (policy.primitive op).apply (args.map (eval policy collection repertoire valuation · w)) :=
  StringSequenceProofs.eval_numeric policy collection repertoire valuation unit op found args w

/-- The expanded `Len` is the reference choice `Value.lenChoice` of its operand. -/
theorem eval_lenTerm (slot : Nat) {s : Expr} {v : Value.{u}}
    (hs : Denotes policy collection repertoire valuation s v) (w : Nat → Value.{u}) :
    eval policy collection repertoire valuation (lenTerm slot s) w =
      Value.lenChoice policy.numeric policy.choice v :=
  StringSequenceProofs.eval_lenTerm policy collection repertoire valuation slot hs w

/-- The expanded `s \o t` is the pinned body at the operands' integer `Len` choices. -/
theorem eval_concatTerm {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr} {s t : Value.{u}}
    {la lb : Int}
    (h₁ : Denotes policy collection repertoire valuation s₁ s)
    (h₂ : Denotes policy collection repertoire valuation s₂ s)
    (h₃ : Denotes policy collection repertoire valuation s₃ s)
    (h₄ : Denotes policy collection repertoire valuation s₄ s)
    (k₁ : Denotes policy collection repertoire valuation t₁ t)
    (k₂ : Denotes policy collection repertoire valuation t₂ t)
    (ls : Value.lenChoice policy.numeric policy.choice s = .integer la)
    (lt : Value.lenChoice policy.numeric policy.choice t = .integer lb) (w : Nat → Value.{u}) :
    eval policy collection repertoire valuation (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄) w =
      Value.concatBody policy.numeric s t la lb :=
  StringSequenceProofs.eval_concatTerm policy collection repertoire valuation h₁ h₂ h₃ h₄ k₁ k₂ ls lt w

/-- The expanded `SubSeq` is `Value.subSeq` for every first operand and integer bounds. -/
theorem eval_subSeqTerm {key : Nat} {s m₁ n m₂ : Expr} {v : Value.{u}} {m k : Int}
    (hs : Denotes policy collection repertoire valuation s v)
    (hm₁ : Denotes policy collection repertoire valuation m₁ (.integer m))
    (hn : Denotes policy collection repertoire valuation n (.integer k))
    (hm₂ : Denotes policy collection repertoire valuation m₂ (.integer m)) (w : Nat → Value.{u}) :
    eval policy collection repertoire valuation (subSeqTerm key s m₁ n m₂) w =
      Value.subSeq policy.numeric v m k :=
  StringSequenceProofs.eval_subSeqTerm policy collection repertoire valuation hs hm₁ hn hm₂ w

/-! ### Decoded strings -/

/-- `Len` of a decoded string is its character count. -/
theorem denotes_lenTerm_string (slot : Nat) {s : Expr} {value : String}
    (hs : Denotes policy collection repertoire valuation s (Value.string value)) :
    Denotes policy collection repertoire valuation (lenTerm slot s) (.integer value.length) := fun w => by
  rw [eval_lenTerm policy collection repertoire valuation slot hs, Value.lenChoice_string]

/-- On tuple operands the expanded `\o` is the tuple of the appended lists. -/
theorem denotes_concatTerm_tuple {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr}
    {xs ys : List Value.{u}}
    (h₁ : Denotes policy collection repertoire valuation s₁ (.tuple xs))
    (h₂ : Denotes policy collection repertoire valuation s₂ (.tuple xs))
    (h₃ : Denotes policy collection repertoire valuation s₃ (.tuple xs))
    (h₄ : Denotes policy collection repertoire valuation s₄ (.tuple xs))
    (k₁ : Denotes policy collection repertoire valuation t₁ (.tuple ys))
    (k₂ : Denotes policy collection repertoire valuation t₂ (.tuple ys)) :
    Denotes policy collection repertoire valuation (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄)
      (.tuple (xs ++ ys)) := fun w => by
  rw [eval_concatTerm policy collection repertoire valuation h₁ h₂ h₃ h₄ k₁ k₂
    (Value.lenChoice_tuple _ _ xs) (Value.lenChoice_tuple _ _ ys), Value.concatBody_tuple]

/-- `\o` of two decoded strings is the decoded concatenation. -/
theorem denotes_concatTerm_string {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr} {s t : String}
    (h₁ : Denotes policy collection repertoire valuation s₁ (Value.string s))
    (h₂ : Denotes policy collection repertoire valuation s₂ (Value.string s))
    (h₃ : Denotes policy collection repertoire valuation s₃ (Value.string s))
    (h₄ : Denotes policy collection repertoire valuation s₄ (Value.string s))
    (k₁ : Denotes policy collection repertoire valuation t₁ (Value.string t))
    (k₂ : Denotes policy collection repertoire valuation t₂ (Value.string t)) :
    Denotes policy collection repertoire valuation (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄)
      (Value.string (s ++ t)) := fun w => by
  rw [eval_concatTerm policy collection repertoire valuation h₁ h₂ h₃ h₄ k₁ k₂
    (Value.lenChoice_string _ _ s) (Value.lenChoice_string _ _ t), Value.concatBody_string]

/-- In-domain `SubSeq(s, m, n)`, `1 ≤ m ≤ n + 1 ≤ Len(s) + 1`, of a decoded
string is the decoded substring. -/
theorem denotes_subSeqTerm_string {key : Nat} {s m₁ n m₂ : Expr} {value : String} {m k : Int}
    (hs : Denotes policy collection repertoire valuation s (Value.string value))
    (hm₁ : Denotes policy collection repertoire valuation m₁ (.integer m))
    (hn : Denotes policy collection repertoire valuation n (.integer k))
    (hm₂ : Denotes policy collection repertoire valuation m₂ (.integer m))
    (lo : 1 ≤ m) (hi : k ≤ value.length) (ordered : m ≤ k + 1) :
    Denotes policy collection repertoire valuation (subSeqTerm key s m₁ n m₂)
      (Value.string (String.ofList ((value.toList.drop (m - 1).toNat).take (k + 1 - m).toNat))) :=
  fun w => by
    rw [eval_subSeqTerm policy collection repertoire valuation hs hm₁ hn hm₂,
      Value.subSeq_string _ _ lo hi ordered]

end Silmaril.Logic.Temporal.TLA.DataElab.StringSequences
