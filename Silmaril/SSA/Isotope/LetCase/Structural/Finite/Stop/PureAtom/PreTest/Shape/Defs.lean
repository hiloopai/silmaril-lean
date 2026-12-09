module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Defs

/-! # Request trees with per-shape continuations

A `GTree Γ A` is a request tree over `PreTest.TSig` whose requests have
**arbitrary finite reply types**: any type built from atoms, unit, products and
sums (and the empty type). Reply handling is not dispatched constructor by
constructor; it goes through the reply type's finite shape decomposition
(`Shape`, from the structural `Stop` development):

- a shape `s : Shape R` is one constructor pattern of `R` whose holes are atoms:
  for `(a × a) + unit` the shapes are `inl (pair (atom a) (atom a))` and
  `inr unit`;
- `s.extend Γ` appends one fresh atom slot per hole (a unit shape adds none),
  and `s.open Γ t` reindexes a continuation `t` over `Γ, x : R` to that context,
  substituting the shape's value for `x`.

Nodes:
- `skel S`: a one-sided request/test tree `S : Skel Γ A` (as in `Trees` and
  `Opaque`: tests of atom slots, requests with atom, pair or sum replies, and
  opaque test-free leaves), read on its left side;
- `req k p v body next`: the request `let x = r_p(v) in body` on a typed
  `PreProd` symbolic operand `v`, with its typed continuation `body` over
  `Γ, x : trg k`, and, for every reply shape `s`, a continuation tree
  `next s` over `s.extend Γ`.

`Coherent` ties the two together: each `next s` is, derivably, the shape's
opening of `body`. The term of a tree is built from the leaves and the
`body` fields only, so a tree runs its request **once** and branches on the
reply inside `body`; different shapes may follow different effect schedules.

Tests appear inside the `skel` subtrees, in particular on the fresh atom
slots of a reply shape. `Aligned T U` says two trees agree on their generic
request nodes (same keys, label and operand free); below those, their `skel`
subtrees are independent.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Equiv Tm)
open Reply (Γ₀)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- Request trees with per-shape continuations, ending in request/test trees. -/
inductive GTree (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Type where
  | skel {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
      (S : Skel G gsrc gtrg K P src trg a₀ Γ A) : GTree G gsrc gtrg K P src trg a₀ Γ A
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p : P k)
      (v : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (src k))
      {body : Tm Empty (TSig G gsrc gtrg K P src trg a₀) (n + 1)}
      (typed : Derivation (TSig G gsrc gtrg K P src trg a₀) Γ₀ (Γ.snoc (trg k)) body A)
      (next : (s : Shape (trg k)) → GTree G gsrc gtrg K P src trg a₀ (s.extend Γ).2 A) :
      GTree G gsrc gtrg K P src trg a₀ Γ A

local notation "GT" => GTree G gsrc gtrg K P src trg a₀

namespace GTree

/-- The term of a tree: one request per node, continuing with its `body`. -/
def term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → GT Γ A → Tm Empty Σ' n
  | _, _, _, .skel S => S.term true
  | _, _, _, .req k p v (body := b) _ _ => .let₁ (.op (TSig.eprim k p) v.term) b

/-- The derivation of the term. -/
def termDer : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : GT Γ A) →
    Derivation Σ' Γ₀ Γ T.term A
  | _, _, _, .skel S => S.termDer true
  | _, _, _, .req k p v typed _ => .let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) typed

/-- Every reply shape's continuation tree is, derivably, that shape's opening of
the request's `body`. -/
def Coherent : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → GT Γ A → Prop
  | _, _, _, .skel _ => True
  | _, Γ, A, .req _ _ _ (body := b) _ next =>
    ∀ s, Equiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ b) (next s).term A ∧ (next s).Coherent

/-- Two trees with the same generic request nodes: the same key at each node,
and aligned continuations for every reply shape. Labels, operands, bodies and
the `skel` subtrees are free. -/
inductive Aligned : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → GT Γ A → GT Γ A → Prop
  | skel {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (S S' : Skel G gsrc gtrg K P src trg a₀ Γ A) :
      Aligned (.skel S) (.skel S')
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p p' : P k)
      (v v' : Free Σ' false Γ (src k)) {b b' : Tm Empty Σ' (n + 1)}
      (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (db' : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b' A)
      (next next' : (s : Shape (trg k)) → GT (s.extend Γ).2 A)
      (h : ∀ s, Aligned (next s) (next' s)) :
      Aligned (.req k p v db next) (.req k p' v' db' next')

end GTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
