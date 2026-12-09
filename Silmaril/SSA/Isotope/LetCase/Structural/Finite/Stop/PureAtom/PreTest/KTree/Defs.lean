module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs

/-! # Tests keyed by symbolic atoms

A `KTree Γ A` is a request/test tree whose test **keys** are typed symbolic
atom expressions `e : Free Σ false Γ (base a₀)`: input slots, and atom-result
leaf projections of pure generator applications `g(v)` to symbolic values
(nested applications included). Its leaves are typed terms (test-free for user
trees, `TLeaves`), and its **generic requests** `req k p v next` are those of
`BTree`: the body is built from one continuation tree per reply shape over the
shape's fresh atom slots (`elimAt`, `BTree.contRen`). A slot test is the key
`Free.var i`.

- `test e L R` is `case test(e) of inl _ => L | inr _ => R`, where `e` is read
  as its term `e.term` (a projection of a generator call, or a slot);
- `prune e b T` resolves every test whose key is **syntactically** `e` to its
  branch `b`; inside the continuation of a reply shape `s` the key is
  `e.rename (s.weaken Γ)`, the same symbolic atom over the shape's extended
  context. Keys are compared as symbolic values (classically);
- `Avoid e T`: no test of `T` is keyed by `e`.

In a test model the test answers from the **code** of the key: in the code
model, a generator application's atom has the code `Code.app g (…)` of its
operand's code. Equal symbolic keys therefore share their answer at every
valuation; distinct symbolic keys have distinct codes at separated
valuations (`free_eval_injective`), which is what readback uses.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- Test trees keyed by symbolic atoms, with generic requests. -/
inductive KTree (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Type where
  | leaf {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
      {t : Tm Empty (TSig G gsrc gtrg K P src trg a₀) n}
      (d : Derivation (TSig G gsrc gtrg K P src trg a₀) Γ₀ Γ t A) :
      KTree G gsrc gtrg K P src trg a₀ Γ A
  | test {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
      (e : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (.base a₀))
      (L R : KTree G gsrc gtrg K P src trg a₀ Γ A) : KTree G gsrc gtrg K P src trg a₀ Γ A
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p : P k)
      (v : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (src k))
      (next : (s : Shape (trg k)) → KTree G gsrc gtrg K P src trg a₀ (s.extend Γ).2 A) :
      KTree G gsrc gtrg K P src trg a₀ Γ A

local notation "KT" => KTree G gsrc gtrg K P src trg a₀

namespace KTree

/-- The term of a tree; a request body is built from its continuations as in
`BTree`. -/
def term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → KT Γ A → Tm Empty Σ' n
  | _, _, _, .leaf (t := t) _ => t
  | _, _, _, .test e L R => .case (.op TSig.test e.term) L.term.lift R.term.lift
  | _, Γ, _, .req k p v next => .let₁ (.op (TSig.eprim k p) v.term)
      (elimAt (trg k) (Γ.snoc (trg k)) 0 (fun s => (next s).term.rename (BTree.contRen s).toFun))

/-- The derivation of the term. -/
def termDer : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : KT Γ A) →
    Derivation Σ' Γ₀ Γ T.term A
  | _, _, _, .leaf d => d
  | _, _, _, .test e L R => .case (.op (f := (TSig.test : Σ')) e.derivation)
      (L.termDer.lift (B := .unit)) (R.termDer.lift (B := .unit))
  | _, Γ, _, .req k p v next => .let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation)
      (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl (fun s => (next s).termDer.rename (BTree.contRen s)))

open Classical in
/-- Resolve every test keyed by `e` to its branch `b`; inside the continuation
of a reply shape `s`, the key is `e` renamed along `s`'s weakening. -/
noncomputable def prune : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    Free Σ' false Γ (.base a₀) → Bool → KT Γ A → KT Γ A
  | _, _, _, _, _, .leaf d => .leaf d
  | _, _, _, e, b, .test e' L R =>
    if e' = e then (if b then prune e b L else prune e b R)
    else .test e' (prune e b L) (prune e b R)
  | _, Γ, _, e, b, .req k p v next =>
    .req k p v (fun s => prune (e.rename (s.weaken Γ)) b (next s))

/-- Every leaf is syntactically test-free. -/
def TLeaves : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → KT Γ A → Prop
  | _, _, _, .leaf (t := t) _ => TFree t
  | _, _, _, .test _ L R => L.TLeaves ∧ R.TLeaves
  | _, _, _, .req _ _ _ next => ∀ s, (next s).TLeaves

/-- No test is keyed by `e` (renamed into every reply continuation). -/
def Avoid : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    Free Σ' false Γ (.base a₀) → KT Γ A → Prop
  | _, _, _, _, .leaf _ => True
  | _, _, _, e, .test e' L R => e' ≠ e ∧ L.Avoid e ∧ R.Avoid e
  | _, Γ, _, e, .req _ _ _ next => ∀ s, (next s).Avoid (e.rename (s.weaken Γ))

/-- The number of nodes, summing the continuations of every reply shape. -/
def size : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → KT Γ A → Nat
  | _, _, _, .leaf _ => 1
  | _, _, _, .test _ L R => L.size + R.size + 1
  | _, _, _, .req k _ _ next => ((Shape.all (trg k)).map (fun s => (next s).size)).sum + 1

end KTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
