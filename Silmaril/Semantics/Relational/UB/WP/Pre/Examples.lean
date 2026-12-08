module

public import Silmaril.Semantics.Relational.UB.WP.Pre.Thms

/-!
# Checked examples for input preimage WPs

Examples for `Catastrophic` (the main UB monad), `NonemptyCatastrophic` (the `NSet`-like
subtype), and the pure powerset embedding (via `Catastrophic.defined`).

## NSet remark

`NonemptyCatastrophic α = WithoutBottom (Catastrophic α)` does NOT form a complete lattice
under inclusion order on a general type: `no_common_lower_bound` shows that two singletons
`{a}` and `{b}` (with `a ≠ b`) have no common lower bound in `NonemptyCatastrophic`. Hence
the inf/sup candidate theory is stated for `Catastrophic` only; the `WithoutBottom` context
still supports `notTop` and `leTarget` down-closed results (by embedding into `Catastrophic`).
-/

namespace Silmaril.Relational.UB.Pre.Examples

open Catastrophic

/-! ## I. Basic law checks -/

-- Pure-input reduction: binding a pure input reduces to applying the continuation.
example (f : Nat → Catastrophic Bool) (Q : Catastrophic Bool → Prop) (n : Nat) :
    Pre f Q (pure n) ↔ Q (f n) := pre_pure f Q n

-- Composition: Pre f (Pre g Q) = Pre (fun a => bind (f a) g) Q
example (f : Nat → Catastrophic Bool) (g : Bool → Catastrophic Nat) (Q : Catastrophic Nat → Prop) :
    ∀ x : Catastrophic Nat, Pre f (Pre g Q) x ↔ Pre (fun a => bind (f a) g) Q x :=
  pre_comp f g Q

-- A `⊤` input always satisfies notBottom, fails notTop.
example (f : Nat → Catastrophic Nat) : notTop f ⊤ ↔ False := by simp
example (f : Nat → Catastrophic Nat) : notBottom f ⊤ ↔ True := by
  simp only [notBottom_iff, bind_top]
  exact ⟨fun _ => trivial, fun _ h => absurd h.symm WithTop.coe_ne_top⟩

-- ⊥ passes notTop vacuously (empty bind), fails notBottom.
example (f : Nat → Catastrophic Nat) : notTop f ⊥ ↔ True := by simp [bind_bot]
example (f : Nat → Catastrophic Nat) : notBottom f ⊥ ↔ False := by
  simp only [notBottom_iff, bind_bot]
  exact ⟨fun h => h rfl, False.elim⟩

-- leTarget and geTarget on pure: check threshold comparison.
example (f : Nat → Catastrophic Nat) (t : Catastrophic Nat) (n : Nat) :
    leTarget f t (pure n) ↔ f n ≤ t := by simp
example (f : Nat → Catastrophic Nat) (t : Catastrophic Nat) (n : Nat) :
    geTarget f t (pure n) ↔ t ≤ f n := by simp

/-! ## II. Down-closed and up-closed checks -/

-- leTarget is down-closed: a smaller input still achieves the postcondition.
example (f : Nat → Catastrophic Nat) (t : Catastrophic Nat) :
    leTarget f t (defined ∅) := by
  simp only [leTarget_iff, show (defined (∅ : Set Nat) : Catastrophic Nat) = ⊥ from rfl,
             bind_bot, bot_le]

-- geTarget is up-closed: a larger input still satisfies the lower bound.
example (f : Nat → Catastrophic Nat) (t : Catastrophic Nat)
    (x y : Catastrophic Nat) (hxy : x ≤ y) (hx : geTarget f t x) : geTarget f t y :=
  geTarget_of_le hxy hx

-- notTop down-closed: smaller input still safe.
example (f : Nat → Catastrophic Nat)
    (x y : Catastrophic Nat) (hxy : x ≤ y) (hy : notTop f y) : notTop f x :=
  notTop_of_le hxy hy

-- notBottom up-closed: larger input still non-empty.
example (f : Nat → Catastrophic Nat)
    (x y : Catastrophic Nat) (hxy : x ≤ y) (hx : notBottom f x) : notBottom f y :=
  notBottom_of_le hxy hx

/-! ## III. Set (Catastrophic.defined) examples -/

/-- For pure-powerset computations (defined sets, no UB), `bind` is set-biUnion. -/
example (s : Set Nat) (f : Nat → Set Nat) :
    bind (defined s) (fun n => defined (f n)) = defined (⋃ n ∈ s, f n) :=
  bind_defined_defined s f

/-- `leTarget` for defined sets is result-set inclusion. -/
example (s : Set Nat) (f : Nat → Set Nat) (t : Set Nat) :
    leTarget (fun n => defined (f n)) (defined t) (defined s) ↔
    ⋃ n ∈ s, f n ⊆ t := by
  simp [leTarget_iff, bind_defined_defined, defined_le_defined]

/-- `geTarget` for defined sets is reverse inclusion. -/
example (s : Set Nat) (f : Nat → Set Nat) (t : Set Nat) :
    geTarget (fun n => defined (f n)) (defined t) (defined s) ↔
    t ⊆ ⋃ n ∈ s, f n := by
  simp [geTarget_iff, bind_defined_defined, defined_le_defined]

/-! ## IV. UB monad examples -/

/-- A continuation that is `⊤` at a specific value: notTop requires that value not be reached. -/
private noncomputable def ubAtFalse : Bool → Catastrophic Bool
  | true  => defined {true}
  | false => ⊤

example (s : Set Bool) : notTop ubAtFalse (defined s) ↔ false ∉ s := by
  simp only [notTop_iff]
  constructor
  · intro h hs
    exact h ((bind_eq_top_iff (defined s) ubAtFalse).mpr (Or.inr ⟨false, hs, rfl⟩))
  · intro h hbind
    rcases (bind_eq_top_iff (defined s) ubAtFalse).mp hbind with hS | ⟨a, ha, hfa⟩
    · exact absurd hS WithTop.coe_ne_top
    · cases a with
      | true => exact absurd hfa (show ubAtFalse true ≠ ⊤ from WithTop.coe_ne_top)
      | false => exact h ha

/-- `leTarget` with `⊤` as threshold is `notTop`. -/
example (f : Nat → Catastrophic Nat) (x : Catastrophic Nat) :
    leTarget f ⊤ x := leTarget_iff f ⊤ x |>.mpr le_top

/-- Greatest precondition for `leTarget`: the sSup of satisfying set satisfies the postcondition. -/
example (f : Bool → Catastrophic Bool) (t : Catastrophic Bool) :
    leTarget f t (leTargetGreatest f t) :=
  leTargetGreatest_satisfies f t

/-- Adjointhood: `bind x f ≤ t ↔ x ≤ leTargetGreatest f t`. -/
example (f : Bool → Catastrophic Bool) (t : Catastrophic Bool) (x : Catastrophic Bool) :
    leTarget f t x ↔ x ≤ leTargetGreatest f t :=
  leTarget_greatest_iff f t x

/-! ## V. NonemptyCatastrophic (NSet) note

`NonemptyCatastrophic α = {x : Catastrophic α // x ≠ ⊥}` inherits `notTop` down-closure
and `leTarget` down-closure from `Catastrophic` by coercing to the ambient type.
It has NO complete lattice structure in general (see `no_common_lower_bound`),
so the inf/sup candidate theory does not apply directly. -/

/-- `notTop` transfers from `Catastrophic` to `NonemptyCatastrophic` via the embedding. -/
example (f : Bool → Catastrophic Bool) (x y : NonemptyCatastrophic Bool)
    (hxy : x.val ≤ y.val) (hy : notTop f y.val) : notTop f x.val :=
  notTop_of_le hxy hy

/-- For the same reason, the powerset WP (leTarget for defined sets) applies to
`NonemptyCatastrophic` via coercion. -/
example (f : Bool → Catastrophic Bool) (t : Catastrophic Bool)
    (x y : NonemptyCatastrophic Bool) (hxy : x.val ≤ y.val)
    (hy : leTarget f t y.val) : leTarget f t x.val :=
  leTarget_of_le hxy hy

end Silmaril.Relational.UB.Pre.Examples
