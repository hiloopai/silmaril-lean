module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange.Defs

/-! # Opening composite input contexts down to `BTree` witnesses

`btree_iff` needs an **atomic** input context: its readback runs the trees at
the canonical input codes, one distinct code per atom slot. A composite input
slot (a product, a sum, unit) has no such code, so terms over it are compared
by **opening** it at each of its finitely many shapes.

- `BTree.built C`: the term over `Γ, x : X` that eliminates the input `x` by its
  shape (`elimAt`) and continues with the tree `C s` of each shape `s`, renamed
  into the elimination (`BTree.contRen`), exactly as a request body is built;
- `CPlan Γ t u A`: an **opening plan** for the pair of terms `t`, `u` over `Γ`,
  ending in `BTree` witnesses over atomic contexts:
  - `leaf`: the context is atomic and `t`, `u` are derivably equal
    (`AbortEquiv`, the native equations with typed empty sequencing) to the terms
    of trees `T`, `U` with syntactically test-free leaves;
  - `shape`: the newest slot has type `X`; for **each** shape `s` of `X`, a plan
    for the openings `s.open Γ t`, `s.open Γ u` over the shape's flattened atom
    slots `(s.extend Γ).2`;
  - `exch`: a plan after moving slot `k` to the newest position
    (`exchangeFun`), so that any slot can be opened;
- `CPlan.Leaves W R`: the relation `R` holds between the two witnesses at every
  leaf.

A plan is **assumed data**: it supplies one witness per input shape for each
side. Nothing here normalizes arbitrary mixed syntax into trees.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "BT" => BTree G gsrc gtrg K P src trg a₀

namespace BTree

/-- Eliminate the newest input `x : X` by its shape and continue with the tree
of each shape. -/
def built {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α}
    (C : (s : Shape X) → BT (s.extend Γ).2 A) : Tm Empty Σ' (n + 1) :=
  elimAt X (Γ.snoc X) 0 (fun s => (C s).term.rename (contRen s).toFun)

/-- The derivation of a built term. -/
def builtDer {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α}
    (C : (s : Shape X) → BT (s.extend Γ).2 A) : Derivation Σ' Γ₀ (Γ.snoc X) (built C) A :=
  elimDer X (Γ.snoc X) 0 rfl (fun s => (C s).termDer.rename (contRen s))

end BTree

/-- **An opening plan** for `t`, `u` over `Γ`: open composite slots by their
shapes, one at a time, down to atomic contexts, where both sides are derivably
`BTree`s with test-free leaves. -/
inductive CPlan (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) (A : Ty α) :
    {n : Nat} → BoundCtx (Ty α) n → Tm Empty (TSig G gsrc gtrg K P src trg a₀) n →
      Tm Empty (TSig G gsrc gtrg K P src trg a₀) n → Type where
  | leaf {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty (TSig G gsrc gtrg K P src trg a₀) n}
      (hΓ : Atomic Γ) (T U : BTree G gsrc gtrg K P src trg a₀ Γ A) (hT : T.TLeaves)
      (hU : U.TLeaves) (ht : AbortEquiv TEff.pure Γ₀ Γ t T.term A)
      (hu : AbortEquiv TEff.pure Γ₀ Γ u U.term A) : CPlan G gsrc gtrg K P src trg a₀ A Γ t u
  | shape {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
      {t u : Tm Empty (TSig G gsrc gtrg K P src trg a₀) (n + 1)}
      (next : (s : Shape X) →
        CPlan G gsrc gtrg K P src trg a₀ A (s.extend Γ).2 (s.open Γ t) (s.open Γ u)) :
      CPlan G gsrc gtrg K P src trg a₀ A (Γ.snoc X) t u
  | exch {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)}
      {t u : Tm Empty (TSig G gsrc gtrg K P src trg a₀) (n + 1)} (k : Fin (n + 1))
      (next : CPlan G gsrc gtrg K P src trg a₀ A ((removeSlot Γ k).snoc (Γ.get k))
        (t.rename (exchangeFun Γ k)) (u.rename (exchangeFun Γ k))) :
      CPlan G gsrc gtrg K P src trg a₀ A Γ t u

local notation "CP" => CPlan G gsrc gtrg K P src trg a₀

/-- The relation `R` holds between the two witnesses at every leaf of a plan. -/
def CPlan.Leaves {A : Ty α}
    (R : {m : Nat} → {Δ : BoundCtx (Ty α) m} → BT Δ A → BT Δ A → Prop) :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t u : Tm Empty Σ' n} → CP A Γ t u → Prop
  | _, _, _, _, .leaf _ T U _ _ _ _ => R T U
  | _, _, _, _, .shape next => ∀ s, (next s).Leaves R
  | _, _, _, _, .exch _ next => next.Leaves R

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
