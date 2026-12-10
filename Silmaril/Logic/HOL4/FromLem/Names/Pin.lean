module

public import Silmaril.Logic.HOL4.FromLem.Assertion.Thms

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem

variable {O : TypeOps} (B : Library O)

/-- Move a single nominal type to a known qualified identity. -/
structure Library.Pin (B : Library O) where
  source : Nominal
  target : QName
  external : target.thy ≠ "min"
  num : target ≠ ⟨"num", "num"⟩
  list : target ≠ ⟨"list", "list"⟩
  prod : target ≠ ⟨"pair", "prod"⟩
  unused : O target = none

namespace Library.Pin

variable {B} (p : B.Pin)

def ops : TypeOps := fun q => if q = p.target then some p.source.1.arity else O q

theorem avoids (x : Nominal) : B.name x ≠ p.target :=
  fun h => by have e := B.arity x; rw [h, p.unused] at e; cases e

local instance (n : Nat) : DecidableEq (Fin n → Nat) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) funext_iff.symm

def key (x : Nominal) : QName := if x = p.source then p.target else B.name x

def library : Library p.ops where
  name := p.key
  arity x := by
    by_cases h : x = p.source
    · simp [key, ops, h]
    · simp [key, ops, h, p.avoids, B.arity]
  external x := by unfold key; split <;> first | exact p.external | exact B.external x
  num := by simp [ops, p.num.symm, B.num]
  list := by simp [ops, p.list.symm, B.list]
  prod := by simp [ops, p.prod.symm, B.prod]

theorem injective (h : B.Separated) : Function.Injective p.key := by
  intro x y e
  unfold key at e
  split at e <;> split at e <;> grind [avoids, Library.Separated.inj]

theorem separated (h : B.Separated) : p.library.Separated where
  inj := p.injective h
  num x := by simp only [library, key]; split <;> first | exact p.num | exact h.num x
  list x := by simp only [library, key]; split <;> first | exact p.list | exact h.list x
  prod x := by simp only [library, key]; split <;> first | exact p.prod | exact h.prod x

end Library.Pin
end Silmaril.Logic.HOL4.FromLem
