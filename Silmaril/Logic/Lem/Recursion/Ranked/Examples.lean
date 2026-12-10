module

public import Silmaril.Logic.Lem.Recursion.Ranked.Coverage
public import Silmaril.Logic.Lem.Library.Scalar.Defs

/-! # A quotient loop on different carriers and under a divergent import -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Examples
open Core
open Indreln.Binders (global)

abbrev token : Ty 0 := Library.Scalar.atom ["Input"] "token"

inductive Symbols : Scheme → Type
  | zero : Symbols ⟨0, .arr token .bool⟩
  | next : Symbols ⟨0, .arr token token⟩

abbrev F : Fragment := ⟨Symbols⟩

/-- Return the last nonzero key, or the supplied accumulator if already stopped. -/
def last : Arms F token token token :=
  ⟨.app (global .zero) (.var 0), .var 0, .app (global .next) (.var 0), .var 1⟩

abbrev scalar : TypeModel := ⟨fun _ _ _ => ⟨Nat, 0⟩⟩
abbrev tagged : TypeModel := ⟨fun _ _ _ => ⟨Nat × Bool, (0, false)⟩⟩

def divide (d : Nat) : @Model scalar F
  | _, .zero, _ => fun (x : Nat) => x == 0
  | _, .next, _ => fun (x : Nat) => x / d

def flip : @Model tagged F
  | _, .zero, _ => fun (x : Nat × Bool) => x.1 == 0
  | _, .next, _ => fun (x : Nat × Bool) => (x.1 / 10, !x.2)

def decRank (δ : TyEnv 0) : last.Rank (divide 10) δ :=
  last.quotientRank _ δ id (fun _ => 10)
    (by rintro x rfl; rfl) (fun _ _ => by decide) (fun _ _ => rfl)

def taggedRank (δ : TyEnv 0) : last.Rank flip δ :=
  (decRank δ).pullback (N := flip) (ε := δ) Prod.fst (fun _ h => ⟨h, rfl⟩)

def same (x : Nat) (y : Nat × Bool) : Prop := x = y.1

/-- The tag can change on every call. Erasing it commutes with both
least expansions, although the key projection is not injective. -/
theorem erases (δ : TyEnv 0) (x y : Nat × Bool) :
    same ((last.expand (divide 10) decRank) _ (.inr (.fn 0)) δ x.1 y.1)
      ((last.expand flip taggedRank) _ (.inr (.fn 0)) δ x y) :=
  last.related (N := flip) (ε := δ) (decRank δ) same same same (fun _ _ h => congrArg (· == 0) h)
    (fun _ _ _ _ _ h _ => h) (fun _ _ h _ => congrArg (· / 10) h) (fun _ _ _ _ h _ _ => h)
    (last.equations _ decRank δ) (last.equations _ taggedRank δ) _ _ _ _ rfl rfl

def loop : Interpretation F := ⟨scalar, divide 1⟩

theorem not_total : ¬∃ v, Development.totalSolutions last.group loop v := by
  rintro ⟨_, ht, _⟩
  obtain ⟨r⟩ := (last.total_iff_rank _ _).mp (ht Fin.elim0)
  exact Nat.lt_irrefl (r.size (1 : Nat)) (r.decreases (1 : Nat) rfl)

/-- Without the totality requirement, every constant is possible on positive input. -/
def table (z : Nat) : @Model scalar (sig token token token).fragment
  | _, .fn _, _ => fun (x y : Nat) => if x == 0 then y else z

theorem solves (z : Nat) : Development.solutions last.group loop (table z) := by
  apply (last.valid_iff _).mpr; intro δ (x : Nat) (y : Nat)
  change (if x == 0 then y else z) = if x == 0 then y else if x / 1 == 0 then x else z
  simp only [Nat.div_one]; split <;> rfl

theorem table_injective : Function.Injective table :=
  Function.LeftInverse.injective (g := fun (v : @Model scalar (sig token token token).fragment) =>
    (v _ (.fn 0) Fin.elim0 (1 : Nat) (0 : Nat) : Nat)) (fun _ => rfl)

end Silmaril.Logic.Lem.Recursion.Ranked.Examples
