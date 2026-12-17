module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# A depth test for inner equations on Neel Krishnaswami's standard heap

This is a proof device for derivability. Single-cell actions on different
keys commute. A transfer of two or more cells changes every counter,
including those at addresses the program has yet to allocate.
-/

@[expose] public section

namespace SSA.HeapTest.Depth

open SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸]

abbrev Meter (𝔸 : Type) := 𝔸 → ℕ

def weight (D : Finset 𝔸) (x : 𝔸) : ℕ :=
  if 1 < D.card ∨ x ∈ D then 1 else 0

def push (D : Finset 𝔸) (n : Meter 𝔸) : Meter 𝔸 := fun x => n x + weight D x

def pop (D : Finset 𝔸) (n : Meter 𝔸) : Meter 𝔸 := fun x => n x - weight D x

variable (D E : Finset 𝔸) (n : Meter 𝔸)

@[simp] theorem push_empty : push ∅ n = n := by ext x; simp [push, weight]

@[simp] theorem pop_push : pop D (push D n) = n := by ext x; simp [push, pop]

theorem push_swap : push D (push E n) = push E (push D n) := by
  ext x
  simp only [push, Nat.add_right_comm]

theorem pop_swap : pop D (pop E n) = pop E (pop D n) := by
  ext x
  simp only [pop, Nat.sub_sub, Nat.add_comm]

theorem separate_keys {x y : 𝔸} (h : x ≠ y) :
    pop {x} (push {y} n) = push {y} (pop {x} n) := by
  ext a
  by_cases e : a = x <;> simp [push, pop, weight, e, h]

variable [Infinite 𝔸]

def update : (f : SEOp) → (model 𝔸).ty (sig.esrc f) → (model 𝔸).ty (sig.etrg f) →
    Meter 𝔸 → Meter 𝔸
  | .alloc, _, x => push {x}
  | .free, x, _ => pop {x}
  | _, _, _ => id

/-- Distribute the additional result over label products so feedback uses
the same generic iteration as the uninstrumented heap test. -/
abbrev Exit (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : sig.LTy → Type
  | .arr A => (model 𝔸).ty A × Meter 𝔸
  | .prod l k => Exit 𝔸 l ⊕ Exit 𝔸 k
  | .top => PEmpty

def reply : {l : sig.LTy} → Exit 𝔸 l → (model 𝔸).lab l
  | .arr _, x => x.1
  | .prod .., .inl x => .inl (reply x)
  | .prod .., .inr x => .inr (reply x)
  | .top, x => x.elim

def depth : {l : sig.LTy} → Exit 𝔸 l → Meter 𝔸
  | .arr _, x => x.2
  | .prod .., .inl x => depth x
  | .prod .., .inr x => depth x
  | .top, x => x.elim

end SSA.HeapTest.Depth
