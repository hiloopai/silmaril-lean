module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs

/-! # Pure generators with product-tree results beside a primitive preorder

`PTy α` is a finite product tree of atoms and unit, with no sums and no empty
type. `PrSig G gsrc gtrg K P src trg` has two kinds of generators:
- **pure generators** `gen g : gsrc g → (gtrg g).ty`. The argument type
  `gsrc g` is arbitrary. The result is a product tree. These are the only
  primitives passing the purity test `false`;
- **effectful primitives** `prim k p : src k → trg k`, one fibre `P k` for each
  key `k`. Each fibre carries a `Preorder`, as in `Ordered.Preorder.PSig`.

`prodTheory` has the axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`.
No axiom mentions a pure generator.

**Typed paths to atomic leaves.** A result tree `T` has one typed path
`p : LeafPath T.ty a` to each atom leaf, and unit contributes none. `tupleTm T
leaf` assembles a term of type `T.ty` from one term per leaf. `expandCall g t`
binds the argument once and tuples the atom-result projections of the call:
`let x = t in tuple_p (proj_p (g x))`. The argument `t` is evaluated exactly
once, even when the result has no leaf.

The separator `ocodeModel` extends the code model of `PureAtom`:
- a pure generator is a function. On `x` it answers at once with the value
  whose atom at the path `p` is the code `Code.app (gen g) (pathTag p (encode x))`;
- an effectful primitive answers with the own-labelled pending tags and
  exchanges of every primitive below it, at the same operand.

Atom results (`PreGen`) are the trees `.atom a`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

/-- Finite product trees of atoms and unit. -/
inductive PTy (α : Type) : Type where
  | atom (a : α)
  | unit
  | pair (A B : PTy α)

variable {α : Type}

/-- The LetCase type of a product tree. -/
def PTy.ty : PTy α → Ty α
  | .atom a => .base a
  | .unit => .unit
  | .pair A B => .product A.ty B.ty

/-- Assemble a value of a product tree from its atom leaves. -/
def PTy.val {Φ : Type} : (T : PTy α) → ((a : α) → LeafPath T.ty a → Code Φ) → CVal α Φ T.ty
  | .atom a, leaf => leaf a (.here a)
  | .unit, _ => PUnit.unit
  | .pair A B, leaf => (A.val (fun a p => leaf a (.fst p)), B.val (fun a p => leaf a (.snd p)))

/-- Assemble a term of a product tree from one term per atom leaf. -/
def tupleTm {Φ : Type} {n : Nat} : (T : PTy α) → ((a : α) → LeafPath T.ty a → Tm Empty Φ n) →
    Tm Empty Φ n
  | .atom a, leaf => leaf a (.here a)
  | .unit, _ => .unit
  | .pair A B, leaf => .pair (tupleTm A (fun a p => leaf a (.fst p)))
      (tupleTm B (fun a p => leaf a (.snd p)))

/-- Pure generators `gen g : gsrc g → (gtrg g).ty` and effectful primitives
`prim k p : src k → trg k`. -/
inductive PrSig (G : Type) {α : Type} (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type)
    (P : K → Type) (src trg : K → Ty α) : Type where
  | gen (g : G)
  | prim (k : K) (p : P k)

variable {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α}

instance : HasTy (PrSig G gsrc gtrg K P src trg) (Ty α) where
  src
    | .gen g => gsrc g
    | .prim k _ => src k
  trg
    | .gen g => (gtrg g).ty
    | .prim k _ => trg k

/-- Only the pure generators pass the purity test `false`. -/
instance : HasEff (PrSig G gsrc gtrg K P src trg) Bool where
  eff
    | .gen _ => false
    | .prim _ _ => true

/-- `let x = t in tuple_p (proj_p (g x))`: bind the argument once, then tuple the
atom-result projections of the call. -/
def expandCall {n : Nat} (g : G) (t : Tm Empty (PrSig G gsrc gtrg K P src trg) n) :
    Tm Empty (PrSig G gsrc gtrg K P src trg) n :=
  .let₁ t (tupleTm (gtrg g) (fun _ p => projTerm p (.op (.gen g) (.bv 0))))

variable [∀ k, Preorder (P k)]

/-- The primitive axioms `op (prim k p) t ⊑ op (prim k q) t` for `p ≤ q`. -/
def prodTheory : TypedRelation Empty (PrSig G gsrc gtrg K P src trg) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty (PrSig G gsrc gtrg K P src trg) n),
    p ≤ q ∧ a = .op (.prim k p) t ∧ b = .op (.prim k q) t

/-- A pure generator answers with the value of its leaf codes; a primitive
answers with the own-labelled pending traces of every primitive below it. -/
def ocodeModel : Isotope.Semantics.InstructionModel (CVal α (PrSig G gsrc gtrg K P src trg))
    (PrSig G gsrc gtrg K P src trg) (CObs α (PrSig G gsrc gtrg K P src trg)) where
  eval
    | .gen g, x => pure ((gtrg g).val (fun _ p => Code.app (.gen g) (pathTag p (encode x))))
    | .prim k q, x => Tagged.ofOutcomes (⋃ (p : P k) (_ : p ≤ q),
        Tagged.outcomes (pending (α := α) (.prim k p : PrSig G gsrc gtrg K P src trg) x))

/-- Run an exact derivation in the ordered code model. -/
def ocrun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty (PrSig G gsrc gtrg K P src trg) n}
    {A : Ty α} (d : Derivation (PrSig G gsrc gtrg K P src trg) Γ₀ β t A)
    (ρ : Isotope.Semantics.BoundEnv (CVal α (PrSig G gsrc gtrg K P src trg)) β) :
    CObs α (PrSig G gsrc gtrg K P src trg) (CVal α (PrSig G gsrc gtrg K P src trg) A) :=
  d.denote (CVal α (PrSig G gsrc gtrg K P src trg)) ocodeModel (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd
