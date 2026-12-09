module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Defs

/-! # Request/test trees with generic reply shapes

An `HTree Γ A` is a one-sided request/test tree over `PreTest.TSig` in which
every request has an **arbitrary finite reply type** (built from atoms, unit,
products and sums), handled through its finite shape decomposition (`Shape`):

- `leaf d`: a typed term (test-free for user trees, `TLeaves`);
- `test i L R`: `case test(x_i) of inl _ => L | inr _ => R`, on an atom slot of
  the test sort, **anywhere** in the tree: before requests, or after them on
  their reply atoms;
- `req k p v body next`: the request `let x = r_p(v) in body` on a typed
  `PreProd` symbolic operand, with its typed continuation `body` over
  `Γ, x : trg k` and, for every reply shape `s`, a continuation tree `next s`
  over the shape's flattened atom slots `s.extend Γ` (a unit shape adds none).

`Coherent` says each `next s` is, derivably, the shape's opening of `body`.

`Local` is the restriction under which tests are pruned: below a request, the
continuation trees never test a slot from **before** that request (they test
its reply atoms and later slots), and `body` tests only variables it binds
itself (`LTestAt 0`). So pruning a known slot stops at requests, and known test
answers carry into every reply continuation unchanged.

`pruneSlot x b` resolves the tests of `x` above the requests; `TAvoid Pk` says
no test above the requests is on a slot satisfying `Pk`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Equiv Tm)
open Reply (Γ₀)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- All shapes of a type, as a list. -/
def Shape.all : (X : Ty α) → List (Shape X)
  | .base a => [.atom a]
  | .unit => [.unit]
  | .empty => []
  | .product A B => (Shape.all A).flatMap (fun s₁ => (Shape.all B).map (fun s₂ => .pair s₁ s₂))
  | .coprod A B => (Shape.all A).map .inl ++ (Shape.all B).map .inr

/-- Every test applied to a variable is applied to one of the `d` innermost
binders. -/
def LTestAt : {m : Nat} → Nat → Tm Empty Σ' m → Prop
  | _, _, .fv _ => True
  | _, _, .bv _ => True
  | _, _, .unit => True
  | _, d, .op f a => LTestAt d a ∧ ∀ i, a = .bv i → isTest f = true → i.val < d
  | _, d, .let₁ a b => LTestAt d a ∧ LTestAt (d + 1) b
  | _, d, .pair a b => LTestAt d a ∧ LTestAt d b
  | _, d, .let₂ a b => LTestAt d a ∧ LTestAt (d + 2) b
  | _, d, .inl a => LTestAt d a
  | _, d, .inr a => LTestAt d a
  | _, d, .case e l r => LTestAt d e ∧ LTestAt (d + 1) l ∧ LTestAt (d + 1) r
  | _, d, .abort a => LTestAt d a

/-- Request/test trees with generic reply shapes. -/
inductive HTree (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Type where
  | leaf {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
      {t : Tm Empty (TSig G gsrc gtrg K P src trg a₀) n}
      (d : Derivation (TSig G gsrc gtrg K P src trg a₀) Γ₀ Γ t A) :
      HTree G gsrc gtrg K P src trg a₀ Γ A
  | test {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (i : Fin n) (hi : Γ.get i = .base a₀)
      (L R : HTree G gsrc gtrg K P src trg a₀ Γ A) : HTree G gsrc gtrg K P src trg a₀ Γ A
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p : P k)
      (v : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (src k))
      {body : Tm Empty (TSig G gsrc gtrg K P src trg a₀) (n + 1)}
      (typed : Derivation (TSig G gsrc gtrg K P src trg a₀) Γ₀ (Γ.snoc (trg k)) body A)
      (next : (s : Shape (trg k)) → HTree G gsrc gtrg K P src trg a₀ (s.extend Γ).2 A) :
      HTree G gsrc gtrg K P src trg a₀ Γ A

local notation "HT" => HTree G gsrc gtrg K P src trg a₀

namespace HTree

/-- The term of a tree. -/
def term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → HT Γ A → Tm Empty Σ' n
  | _, _, _, .leaf (t := t) _ => t
  | _, _, _, .test i _ L R => .case (.op TSig.test (.bv i)) L.term.lift R.term.lift
  | _, _, _, .req k p v (body := b) _ _ => .let₁ (.op (TSig.eprim k p) v.term) b

/-- The derivation of the term. -/
def termDer : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : HT Γ A) →
    Derivation Σ' Γ₀ Γ T.term A
  | _, _, _, .leaf d => d
  | _, _, _, .test i hi L R => .case (.op (f := (TSig.test : Σ')) (varDerivation i hi))
      (L.termDer.lift (B := .unit)) (R.termDer.lift (B := .unit))
  | _, _, _, .req k p v typed _ => .let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) typed

/-- Every leaf is test-free. -/
def TLeaves : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → HT Γ A → Prop
  | _, _, _, .leaf (t := t) _ => TFree t
  | _, _, _, .test _ _ L R => L.TLeaves ∧ R.TLeaves
  | _, _, _, .req _ _ _ _ next => ∀ s, (next s).TLeaves

/-- Every reply shape's continuation tree is, derivably, that shape's opening of
the request's `body`. -/
def Coherent : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → HT Γ A → Prop
  | _, _, _, .leaf _ => True
  | _, _, _, .test _ _ L R => L.Coherent ∧ R.Coherent
  | _, Γ, A, .req _ _ _ (body := b) _ next =>
    ∀ s, Equiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ b) (next s).term A ∧ (next s).Coherent

/-- No test above the requests is on a slot satisfying `Pk`. -/
def TAvoid : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (Fin n → Prop) → HT Γ A → Prop
  | _, _, _, _, .leaf _ => True
  | _, _, _, Pk, .test i _ L R => ¬ Pk i ∧ L.TAvoid Pk ∧ R.TAvoid Pk
  | _, _, _, _, .req _ _ _ _ _ => True

/-- Tests below a request never look at a slot from before it, and its `body`
tests only variables it binds itself. -/
def Local : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → HT Γ A → Prop
  | _, _, _, .leaf _ => True
  | _, _, _, .test _ _ L R => L.Local ∧ R.Local
  | _, Γ, _, .req _ _ _ (body := b) _ next =>
    LTestAt 0 b ∧ ∀ s, (next s).TAvoid (fun j => ∃ i, (s.weaken Γ).toFun i = j) ∧ (next s).Local

/-- Resolve every test of the slot `x` above the requests to its branch `b`. -/
def pruneSlot : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → Fin n → Bool → HT Γ A → HT Γ A
  | _, _, _, _, _, .leaf d => .leaf d
  | _, _, _, x, b, .test i hi L R =>
    if i = x then (if b then pruneSlot x b L else pruneSlot x b R)
    else .test i hi (pruneSlot x b L) (pruneSlot x b R)
  | _, _, _, _, _, .req k p v typed next => .req k p v typed next

/-- The number of nodes, summing the continuations of every reply shape. -/
def size : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → HT Γ A → Nat
  | _, _, _, .leaf _ => 1
  | _, _, _, .test _ _ L R => L.size + R.size + 1
  | _, _, _, .req k _ _ _ next => ((Shape.all (trg k)).map (fun s => (next s).size)).sum + 1

end HTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
