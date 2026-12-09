module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

/-!
# Basic many-valued truth carriers

This module contains low-level truth carriers that are shared below the Logic
region.  Object-language encodings, institutions and catalogue-specific bridges
belong in their existing higher-level modules; the carriers and their algebraic
conventions live here so semantic fragments can reuse them without importing
`Silmaril.Logic`.

Conventions for `K3`:

* the truth order is `ff < unknown < tt`;
* conjunction is lattice meet in the truth order;
* disjunction is lattice join in the truth order;
* strong Kleene negation reverses `ff`/`tt` and fixes `unknown`; it is not a
  Boolean coercion and not a Boolean-algebra complement;
* information refinement, when needed, is a separate wrapper order.
-/

@[expose] public section

namespace Silmaril.Logic.ManyValued

/-- Strong Kleene truth values. The middle value means unknown. -/
inductive K3 where
  | ff
  | unknown
  | tt
  deriving DecidableEq, Repr

namespace K3

instance : Fintype K3 where
  elems := {ff, unknown, tt}
  complete := by intro a; cases a <;> decide

/-- Rank in the truth order `ff < unknown < tt`. -/
def truthRank : K3 → Nat
  | .ff => 0
  | .unknown => 1
  | .tt => 2

theorem truthRank_injective : Function.Injective truthRank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

instance : LinearOrder K3 := LinearOrder.lift' truthRank truthRank_injective

instance : BoundedOrder K3 where
  bot := ff
  top := tt
  bot_le := by intro a; cases a <;> decide
  le_top := by intro a; cases a <;> decide

/-- Logical negation reverses truth and fixes the unknown value. -/
def neg : K3 → K3
  | .ff => .tt
  | .unknown => .unknown
  | .tt => .ff

/-- Strong Kleene conjunction, the truth meet. -/
abbrev conj (a b : K3) : K3 := a ⊓ b

/-- Strong Kleene disjunction, the truth join. -/
abbrev disj (a b : K3) : K3 := a ⊔ b

/-- Material implication as in the strong Kleene truth table. -/
def materialImp (a b : K3) : K3 := disj (neg a) b

/-- Conjunction of the two directions of material implication. -/
def materialIff (a b : K3) : K3 := conj (materialImp a b) (materialImp b a)

/-- Embed the two classical truth values. -/
def ofBool : Bool → K3
  | false => .ff
  | true => .tt

/-- The unknown value corresponds to `none`. -/
def ofOptionBool : Option Bool → K3
  | none => .unknown
  | some b => ofBool b

/-- Return a Boolean only when the value is known. -/
def toOptionBool : K3 → Option Bool
  | .ff => some false
  | .unknown => none
  | .tt => some true

/-- Observe K3 designation. Only `tt` is designated, so `ff` and `unknown`
both return `false`. -/
def isDesignated : K3 → Bool
  | .tt => true
  | _ => false

/-- A K3 value ordered by refinement of partial information. -/
structure Information where
  val : K3
  deriving DecidableEq, Repr

namespace Information

/-- Unknown refines to any value. A known value only refines to itself. -/
def informationLE (a b : Information) : Prop := a.val = .unknown ∨ a.val = b.val

instance : LE Information := ⟨informationLE⟩

instance : DecidableLE Information := fun a b =>
  show Decidable (a.val = .unknown ∨ a.val = b.val) from inferInstance

/-- Retain a known value only when the two inputs agree. -/
instance : SemilatticeInf Information where
  inf a b := if a = b then a else ⟨.unknown⟩
  le_refl := by rintro ⟨a⟩; cases a <;> decide
  le_trans := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    cases a <;> cases b <;> cases c <;> decide
  le_antisymm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide
  inf_le_left := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide
  inf_le_right := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide
  le_inf := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    cases a <;> cases b <;> cases c <;> decide

instance : OrderBot Information where
  bot := ⟨.unknown⟩
  bot_le _ := Or.inl rfl

/-- Logical negation of the underlying truth value. -/
def neg (a : Information) : Information := ⟨a.val.neg⟩

end Information
end K3

end Silmaril.Logic.ManyValued
