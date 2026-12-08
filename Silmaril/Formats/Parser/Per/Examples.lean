module

import Silmaril.Formats.Parser.Per.Thms
import Silmaril.Formats.Parser.Encoding.Thms

/-!
# Examples of parser-induced PERs

* A functional parser (decimal numerals over `String`): the PER is the kernel of
  the partial function, invalid inputs are related to nothing.
* Strict UTF-8 decoding: no two distinct byte strings decode to the same text, so
  the PER is equality on well-formed UTF-8.
* A nondeterministic parser (halving with either rounding over `Nat`): sharing an
  AST is not transitive, the generated PER relates every pair of inputs, and
  equality of parse fibers relates no two distinct inputs.
* A witness-carrying parser with two derivations of one input.
-/

namespace Silmaril.Formats.Parser.Per.Examples

open CategoryTheory
open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.ParseAST

/-! ## A functional parser: decimal numerals -/

/-- The value of a list of decimal digits, most significant first. -/
def digitsValue (ds : List (Fin 10)) : Nat := ds.foldl (fun n d => 10 * n + d.val) 0

/-- Nonempty decimal digit strings as natural numbers; leading zeros are allowed and the
empty string is rejected. -/
def decimal : ParseAST (List (Fin 10)) Nat :=
  ParseAST.ofPartial fun ds => if ds = [] then none else some (digitsValue ds)

/-- Two spellings of seven are related. -/
example : per decimal [0, 0, 7] [7] :=
  (per_ofPartial _ _ _).2 ⟨7, by decide, by decide⟩

/-- Spellings of different values are not related. -/
example : ¬ per decimal [1, 2] [2, 1] := by
  rw [decimal, per_ofPartial]
  rintro ⟨n, h, h'⟩
  exact absurd (h.trans h'.symm) (by decide)

/-- The invalid (empty) input is not even related to itself. -/
example : ¬ per decimal [] [] := by
  rw [per_refl_iff]
  rintro ⟨n, h⟩
  cases h

/-- For a functional parser the generated PER and fiber equality agree. -/
example : sameParses decimal = per decimal :=
  sameParses_eq_per_of_functional (ParseAST.ofPartial_functional _)

/-! ## Strict UTF-8: the PER is equality on well-formed input -/

theorem per_utf8_iff (b b' : List UInt8) :
    per Encoding.utf8 b b' ↔ b ∈ domain Encoding.utf8 ∧ b = b' := by
  rw [per_eq_sharesAST_of_functional Encoding.utf8_functional]
  constructor
  · rintro ⟨s, hb, hb'⟩
    exact ⟨⟨s, hb⟩, ((Encoding.utf8_iff _ _).1 hb).symm.trans ((Encoding.utf8_iff _ _).1 hb')⟩
  · rintro ⟨⟨s, hb⟩, rfl⟩
    exact ⟨s, hb, hb⟩

/-! ## A nondeterministic parser: halving with either rounding -/

/-- `n` parses to `n / 2` rounded down or rounded up; odd numbers have two parses. -/
def halves : NatParse Nat := fun n m => m = n / 2 ∨ m = (n + 1) / 2

theorem halves_shares_succ (n : Nat) : SharesAST halves n (n + 1) :=
  ⟨(n + 1) / 2, .inr rfl, .inl rfl⟩

/-- `0` and `3` share no AST (`0 ↦ {0}`, `3 ↦ {1, 2}`), so raw overlap is not
transitive along `0, 1, 2, 3`. -/
example : ¬ SharesAST halves 0 3 := by
  rintro ⟨m, h0, h3⟩
  simp only [halves] at h0 h3
  omega

/-- The generated PER connects every pair of inputs. -/
theorem per_halves (s t : Nat) : per halves s t := by
  have h : ∀ n, per halves 0 n := fun n => by
    induction n with
    | zero => exact per_of_parse (a := 0) (.inl rfl) (.inl rfl)
    | succ n ih => exact per_trans ih (.single (halves_shares_succ n))
  exact per_trans (per_symm (h s)) (h t)

/-- Fiber equality is finer: `0 ↦ {0}` and `1 ↦ {0, 1}` are distinguished. -/
example : ¬ sameParses halves 0 1 := by
  rw [sameParses_iff]
  rintro ⟨_, h⟩
  have := (h 1).2 (.inr rfl)
  simp only [halves] at this
  omega

/-- The concrete counterexample to transitivity of raw overlap stated in the API. -/
example : ∃ R : ParseAST (Fin 3) Bool, SharesAST R 0 1 ∧ SharesAST R 1 2 ∧
    ¬ SharesAST R 0 2 ∧ per R 0 2 ∧ ¬ sameParses R 0 1 :=
  sharesAST_not_transitive

/-! ## Sound squares preserve the generated PER -/

/-- Rounding down is one of the parses of `halves`, so the identity AST map is sound
from `graph (· / 2)` to `halves`: the kernel of `(· / 2)` is contained in `per halves`. -/
example : per (ParseAST.graph fun n : Nat => n / 2) ≤ per halves :=
  per_le_of_sound (f := id) fun _ _ h => .inl h.symm

/-- The functor `ParseAST.perFunctor` sends a square to its carrier function. -/
example (X Y : ParseAST.Obj.{0, 0}) (f : X ⟶ Y) (s t : X.S) (h : per X.rel s t) :
    (perFunctor.obj Y).per.rel ((perFunctor.map f).toFun s) ((perFunctor.map f).toFun t) :=
  (perFunctor.map f).map_rel h

/-! ## Witness-carrying parsers -/

/-- Two derivations of `0x00` as `true`, one of `0x01` as `true`, one of `0x02` as `false`. -/
def ambiguous : BytesCST Bool where
  Cst := Fin 4
  yield i := if i.val = 2 then [0x01] else if i.val = 3 then [0x02] else [0x00]
  ast i := i.val ≠ 3

/-- The direct CST generator: the trees `0` and `2` denote the same AST. -/
example : ParseCST.per ambiguous [0x00] [0x01] := by
  rw [ParseCST.per_eq_transGen_sameAST]
  exact .single ⟨(0 : Fin 4), (2 : Fin 4), rfl, rfl, rfl⟩

/-- `0x03` has no tree, so it is related to nothing. -/
example : ¬ ParseCST.per ambiguous [0x03] [0x03] := by
  rw [ParseCST.per_refl_iff]
  rintro ⟨⟨c, _⟩, h⟩
  change (if c = 2 then [0x01] else if c = 3 then [0x02] else [0x00] : List UInt8) = [0x03] at h
  split_ifs at h <;> exact absurd h (by decide)

/-- Canonical spans have the PER of their relation. -/
example : ParseCST.per (ParseCST.ofRel halves) = per halves := by simp

end Silmaril.Formats.Parser.Per.Examples
