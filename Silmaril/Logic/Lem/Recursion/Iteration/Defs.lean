module

public import Silmaril.Logic.Lem.Indreln.Compile.Defs
public import Silmaril.Semantics.Domain.Parameterized.Indexed.Defs

/-! # A stopping test and a tail call with an updated state -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration

structure Loop (α : Type) where
  stop : α → Bool
  next : α → α

/-- A mathematical supply. There is no general finite implementation. -/
structure ForallNat where
  all : (Nat → Bool) → Bool
  sound : ∀ p, all p = true ↔ ∀ n, p n = true

def ForallNat.ofModel {D : Core.TypeModel} (M : @Core.Model D ⟨Indreln.Compile.Quantifier⟩)
    (h : M = @Indreln.Compile.quantifierModel D) : ForallNat :=
  ⟨M _ .all (fun _ => ⟨Nat, 0⟩), by subst M; intro p; exact @decide_eq_true_iff _ (Classical.propDecidable _)⟩

namespace Loop
variable {α : Type} (L : Loop α)

/-- Budget exhaustion returns the current state. It gives no evidence of stopping. -/
def bounded : Nat → α → α
  | 0, x => x
  | n+1, x => if L.stop x then x else bounded n (L.next x)

/-- Only a successful test justifies a return. -/
inductive Trace : α → α → Prop where
  | done {x} : L.stop x = true → Trace x x
  | more {x y} : L.stop x = false → Trace (L.next x) y → Trace x y

def Domain (x : α) := ∃ y, L.Trace x y

def Follows (y x : α) := L.stop x = false ∧ L.next x = y

def Completes (g : α → α) := ∀ x y, L.Trace x y → g x = y

def Step (g : α → α) (x : α) := g x = if L.stop x then x else g (L.next x)

def Solves (g : α → α) := ∀ x, L.Step g x

open Semantics.Domain.Parameterized

/-- One relational unfolding on the complete lattice of partial graphs. -/
def graphStep : Unit × (α → Set α) →o (α → Set α) where
  toFun r x := if L.stop x then {x} else r.2 (L.next x)
  monotone' := by intro u v h x; dsimp; split <;> first | rfl | exact h.2 _

def graph := lfp L.graphStep ()

def hit (x : α) (n : Nat) := L.stop (L.bounded n x)

theorem hasHit (q : ForallNat) (x : α) (h : q.all (fun n => !(L.hit x n)) ≠ true) :
    ∃ n, L.hit x n = true := by
  by_contra! miss
  exact h ((q.sound _).mpr (fun n => by simp [Bool.eq_false_iff.mpr (miss n)]))

/-- Use the full predicate interpretation to detect divergence.
On the domain, return the state at the first successful test. -/
def complete (q : ForallNat) (outside : α → α) (x : α) : α :=
  if h : q.all (fun n => !(L.hit x n)) then outside x
  else L.bounded (Nat.find (L.hasHit q x h)) x

end Loop
end Silmaril.Logic.Lem.Recursion.Iteration
