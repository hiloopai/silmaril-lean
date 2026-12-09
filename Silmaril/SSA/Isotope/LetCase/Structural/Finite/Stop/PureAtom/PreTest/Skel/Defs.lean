module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Defs

/-! # Common skeletons of requests and tests

A `Skel Γ A` is a finite tree shared by two terms over `PreTest.TSig`:
- `leaf dt du ht hu`: each term continues with its own **test-free** typed term;
- `test i L R`: both terms test the atom slot `i` (of the test sort) and continue
  with `L` or `R`; the branches ignore the unit payload (`case test(x_i) of
  inl _ => L | inr _ => R`, with `L` and `R` lifted past the payload);
- `req k p q v next`: both terms send a request with the same key `k` and
  operand `v`, a typed `PreProd` symbolic value over the current context (a
  slot, a tuple or injection of symbolic values, or a pure product-tree
  generator application), with possibly different ordered labels `p` (left)
  and `q` (right). The reply is an **atom**, bound as the newest slot of
  `next`, so later tests may test it;
- `req2 k p q v a b next`: the same with a **pair of atoms** as reply,
  `let (y, z) = r(v) in next`; both components are bound as slots of `next`,
  the flattened atomic context of the reply shape;
- `reqS k p q v a b L R`: the same with a **sum of atoms** as reply,
  normalized to one request followed by a case on its reply:
  `case r(v) of inl y => L | inr z => R`. The request is not duplicated; each
  branch binds its payload as the newest slot.

`S.left` and `S.right` are the two terms. `pruneSlot x b S` resolves every test of
the slot `x` in `S` to its branch `b`, following `x` under the request binders.
`TAvoid Pk S` says no test of `S` is on a slot satisfying `Pk`.

**One-sided trees.** A skeleton read only on its left side (`S.term true`) is an
independent request/test tree of one term; `VLeaf` says its leaves are symbolic
values. Two such trees need not share their test order.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- A common skeleton of requests and tests, with test-free leaves. -/
inductive Skel (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Type where
  | leaf {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {t u : Tm Empty (TSig G gsrc gtrg K P src trg a₀) n}
      (dt : Derivation (TSig G gsrc gtrg K P src trg a₀) Γ₀ Γ t A)
      (du : Derivation (TSig G gsrc gtrg K P src trg a₀) Γ₀ Γ u A)
      (ht : TFree t) (hu : TFree u) : Skel G gsrc gtrg K P src trg a₀ Γ A
  | test {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (i : Fin n) (hi : Γ.get i = .base a₀)
      (L R : Skel G gsrc gtrg K P src trg a₀ Γ A) : Skel G gsrc gtrg K P src trg a₀ Γ A
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p q : P k)
      (v : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (src k)) (a : α) (ha : trg k = .base a)
      (next : Skel G gsrc gtrg K P src trg a₀ (Γ.snoc (trg k)) A) :
      Skel G gsrc gtrg K P src trg a₀ Γ A
  | req2 {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p q : P k)
      (v : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (src k)) (a b : α)
      (ha : trg k = .product (.base a) (.base b))
      (next : Skel G gsrc gtrg K P src trg a₀ ((Γ.snoc (.base a)).snoc (.base b)) A) :
      Skel G gsrc gtrg K P src trg a₀ Γ A
  | reqS {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p q : P k)
      (v : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (src k)) (a b : α)
      (ha : trg k = .coprod (.base a) (.base b))
      (L : Skel G gsrc gtrg K P src trg a₀ (Γ.snoc (.base a)) A)
      (R : Skel G gsrc gtrg K P src trg a₀ (Γ.snoc (.base b)) A) :
      Skel G gsrc gtrg K P src trg a₀ Γ A

local notation "SK" => Skel G gsrc gtrg K P src trg a₀

namespace Skel

/-- The term on one side: `true` is the left term (labels `p`, leaves `t`),
`false` the right term (labels `q`, leaves `u`). -/
def term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → Bool → SK Γ A → Tm Empty Σ' n
  | _, _, _, s, .leaf (t := t) (u := u) _ _ _ _ => bif s then t else u
  | _, _, _, s, .test i _ L R => .case (.op TSig.test (.bv i)) (L.term s).lift (R.term s).lift
  | _, _, _, s, .req k p q v _ _ N =>
    .let₁ (.op (TSig.eprim k (bif s then p else q)) v.term) (N.term s)
  | _, _, _, s, .req2 k p q v _ _ _ N =>
    .let₂ (.op (TSig.eprim k (bif s then p else q)) v.term) (N.term s)
  | _, _, _, s, .reqS k p q v _ _ _ L R =>
    .case (.op (TSig.eprim k (bif s then p else q)) v.term) (L.term s) (R.term s)

/-- The derivation of the term on one side. -/
def termDer : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (s : Bool) → (S : SK Γ A) →
    Derivation Σ' Γ₀ Γ (S.term s) A
  | _, _, _, s, .leaf dt du _ _ => match s with
    | true => dt
    | false => du
  | _, _, _, s, .test i hi L R => .case (.op (f := (TSig.test : Σ')) (varDerivation i hi))
      ((L.termDer s).lift (B := .unit)) ((R.termDer s).lift (B := .unit))
  | _, _, _, s, .req k p q v _ _ N =>
      .let₁ (.op (f := (TSig.eprim k (bif s then p else q) : Σ')) v.derivation) (N.termDer s)
  | _, _, _, s, .req2 k p q v _ _ ha N =>
      .let₂ (opDerivation (f := (TSig.eprim k (bif s then p else q) : Σ')) ha v.derivation)
        (N.termDer s)
  | _, _, _, s, .reqS k p q v _ _ ha L R =>
      .case (opDerivation (f := (TSig.eprim k (bif s then p else q) : Σ')) ha v.derivation)
        (L.termDer s) (R.termDer s)

/-- The left term. -/
abbrev left {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (S : SK Γ A) : Tm Empty Σ' n :=
  S.term true

/-- The right term. -/
abbrev right {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (S : SK Γ A) : Tm Empty Σ' n :=
  S.term false

/-- The number of nodes. -/
def size : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → SK Γ A → Nat
  | _, _, _, .leaf _ _ _ _ => 1
  | _, _, _, .test _ _ L R => L.size + R.size + 1
  | _, _, _, .req _ _ _ _ _ _ N => N.size + 1
  | _, _, _, .req2 _ _ _ _ _ _ _ N => N.size + 1
  | _, _, _, .reqS _ _ _ _ _ _ _ L R => L.size + R.size + 1

/-- Resolve every test of the slot `x` to its branch `b`. -/
def pruneSlot : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → Fin n → Bool → SK Γ A → SK Γ A
  | _, _, _, _, _, .leaf dt du ht hu => .leaf dt du ht hu
  | _, _, _, x, b, .test i hi L R =>
    if i = x then (if b then pruneSlot x b L else pruneSlot x b R)
    else .test i hi (pruneSlot x b L) (pruneSlot x b R)
  | _, _, _, x, b, .req k p q v a ha N => .req k p q v a ha (pruneSlot x.succ b N)
  | _, _, _, x, b, .req2 k p q v a c ha N => .req2 k p q v a c ha (pruneSlot x.succ.succ b N)
  | _, _, _, x, b, .reqS k p q v a c ha L R =>
    .reqS k p q v a c ha (pruneSlot x.succ b L) (pruneSlot x.succ b R)

/-- No test is on a slot satisfying `Pk`. -/
def TAvoid : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (Fin n → Prop) → SK Γ A → Prop
  | _, _, _, _, .leaf _ _ _ _ => True
  | _, _, _, Pk, .test i _ L R => ¬ Pk i ∧ L.TAvoid Pk ∧ R.TAvoid Pk
  | _, _, _, Pk, .req _ _ _ _ _ _ N => N.TAvoid (Fin.cases False Pk)
  | _, _, _, Pk, .req2 _ _ _ _ _ _ _ N => N.TAvoid (Fin.cases False (Fin.cases False Pk))
  | _, _, _, Pk, .reqS _ _ _ _ _ _ _ L R => L.TAvoid (Fin.cases False Pk) ∧ R.TAvoid (Fin.cases False Pk)

/-- Read as a one-sided tree (the left term), every leaf is a symbolic value:
pure, test-free and request-free. -/
def VLeaf : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → SK Γ A → Prop
  | _, Γ, A, .leaf (t := t) _ _ _ _ => ∃ v : Free Σ' false Γ A, t = v.term
  | _, _, _, .test _ _ L R => L.VLeaf ∧ R.VLeaf
  | _, _, _, .req _ _ _ _ _ _ N => N.VLeaf
  | _, _, _, .req2 _ _ _ _ _ _ _ N => N.VLeaf
  | _, _, _, .reqS _ _ _ _ _ _ _ L R => L.VLeaf ∧ R.VLeaf

/-- Equal leaves and ordered labels: refinement by congruence alone. -/
def Mono [∀ k, Preorder (P k)] : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → SK Γ A → Prop
  | _, _, _, .leaf (t := t) (u := u) _ _ _ _ => t = u
  | _, _, _, .test _ _ L R => L.Mono ∧ R.Mono
  | _, _, _, .req _ p q _ _ _ N => p ≤ q ∧ N.Mono
  | _, _, _, .req2 _ p q _ _ _ _ N => p ≤ q ∧ N.Mono
  | _, _, _, .reqS _ p q _ _ _ _ L R => p ≤ q ∧ L.Mono ∧ R.Mono

end Skel

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
