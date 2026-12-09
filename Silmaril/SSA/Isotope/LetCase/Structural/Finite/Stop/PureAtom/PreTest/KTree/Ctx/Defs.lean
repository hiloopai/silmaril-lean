module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange.Defs

/-! # Keyed normal forms over composite input contexts

`kterm_iff` needs an **atomic** input context. A composite input slot (a
product, a sum, unit, empty, nested) is opened at its finitely many shapes, as
for `CPlan` (`BTree.Ctx`), but the witnesses at the atomic leaves are the keyed
normal forms (`KTree.knorm`, total), so they need not be supplied.

- `KPlan A Γ t u`: a **keyed opening plan**, the `shape` and `exch` nodes of
  `CPlan`, ending at atomic contexts. It is a proposition: a plan exists for
  **every** context and every pair of terms (`KPlan.synth`), so it is never an
  assumption of the public theorems;
- `CShape Γ`: a **canonical context leaf**, one shape per input slot;
  `CShape.flat c` is the atomic context of their fresh atom slots (oldest slot
  first, each shape's atoms on top of the older ones), and
  `CShape.assign c : FAssign Γ c.flat` gives each input slot the symbolic value
  of its shape over those atoms (`Free.ofSymbol`, weakened past the newer
  shapes). The keyed normal form of a term at a leaf is
  `KTree.knorm d c.assign`: tests on generator results of exposed components
  become symbolic keys there.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Tm)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- **A keyed opening plan** for `t`, `u` over `Γ`: open composite slots by
their shapes, one at a time (moving a slot to the newest position first if
needed), down to atomic contexts. -/
inductive KPlan (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) (A : Ty α) :
    {n : Nat} → BoundCtx (Ty α) n → Tm Empty (TSig G gsrc gtrg K P src trg a₀) n →
      Tm Empty (TSig G gsrc gtrg K P src trg a₀) n → Prop where
  | leaf {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty (TSig G gsrc gtrg K P src trg a₀) n}
      (hΓ : Atomic Γ) : KPlan G gsrc gtrg K P src trg a₀ A Γ t u
  | shape {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
      {t u : Tm Empty (TSig G gsrc gtrg K P src trg a₀) (n + 1)}
      (next : ∀ s : Shape X,
        KPlan G gsrc gtrg K P src trg a₀ A (s.extend Γ).2 (s.open Γ t) (s.open Γ u)) :
      KPlan G gsrc gtrg K P src trg a₀ A (Γ.snoc X) t u
  | exch {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)}
      {t u : Tm Empty (TSig G gsrc gtrg K P src trg a₀) (n + 1)} (k : Fin (n + 1))
      (next : KPlan G gsrc gtrg K P src trg a₀ A ((removeSlot Γ k).snoc (Γ.get k))
        (t.rename (exchangeFun Γ k)) (u.rename (exchangeFun Γ k))) :
      KPlan G gsrc gtrg K P src trg a₀ A Γ t u

/-- **A canonical context leaf**: one shape per input slot. -/
def CShape : {n : Nat} → BoundCtx (Ty α) n → Type
  | _, .nil => Unit
  | _, .snoc Γ X => CShape Γ × Shape X

/-- The atomic context of a leaf: the fresh atom slots of every shape, the
oldest slot's first. -/
def CShape.flat : {n : Nat} → {Γ : BoundCtx (Ty α) n} → CShape Γ → (m : Nat) × BoundCtx (Ty α) m
  | _, .nil, _ => ⟨0, .nil⟩
  | _, .snoc _ X, c => (c.2 : Shape X).extend (CShape.flat c.1).2

/-- The symbolic value of every input slot at a leaf. -/
def CShape.assign : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : CShape Γ) →
    FAssign Σ' Γ (CShape.flat c).2
  | _, .nil, _ => fun i => i.elim0
  | _, .snoc _ X, c =>
    FAssign.snoc (FAssign.rename (CShape.assign c.1) ((c.2 : Shape X).weaken _))
      (Free.ofSymbol ((c.2 : Shape X).symbol (CShape.flat c.1).2))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
