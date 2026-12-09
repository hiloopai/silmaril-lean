module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTree.Defs

/-! # Request/test trees whose request bodies are built from their shapes

A `BTree Γ A` is a one-sided request/test tree over `PreTest.TSig`:

- `leaf d`: a typed term (test-free for user trees, `TLeaves`; the request
  heads of an opaque leaf are exposed during readback);
- `test i L R`: `case test(x_i) of inl _ => L | inr _ => R`, on any atom slot of
  the test sort, **anywhere**: before a request, between requests, and on slots
  from before a request inside its reply continuations (re-tests included);
- `req k p v next`: a request `let x = r_p(v) in body` whose reply type `trg k`
  is any finite type built from atoms, unit, products and sums, with a
  continuation tree `next s` over the flattened atom slots `s.extend Γ` of
  every reply shape `s`.

The request body is **built** from the continuations (`elimAt`): it eliminates
the reply by `case` (a sum), `let₂` (a product), nothing (unit) or binds nothing
(an atom, which is already a slot), and runs each shape's continuation tree,
renamed into the elimination's context by `Shape.elimRen`. So the body and its
per-shape continuations cannot disagree; no coherence side condition is needed,
and pruning a known test is structural on the continuations.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

variable {α : Type}

/-! ## Eliminating a reply by its shape -/

/-- The binders introduced by eliminating a value of shape `s`: a `case`
payload for a sum, the two components for a product, none for an atom or unit. -/
def Shape.elimCtx : {R : Ty α} → Shape R → {m : Nat} → BoundCtx (Ty α) m →
    (m' : Nat) × BoundCtx (Ty α) m'
  | _, .atom _, _, Δ => ⟨_, Δ⟩
  | _, .unit, _, Δ => ⟨_, Δ⟩
  | _, @Shape.inl _ A _ s, _, Δ => s.elimCtx (Δ.snoc A)
  | _, @Shape.inr _ _ B s, _, Δ => s.elimCtx (Δ.snoc B)
  | _, @Shape.pair _ A B s₁ s₂, _, Δ => s₁.elimCtx (s₂.elimCtx ((Δ.snoc A).snoc B)).2

/-- The number of binders of a shape's elimination. -/
def Shape.depth : {R : Ty α} → Shape R → Nat
  | _, .atom _ => 0
  | _, .unit => 0
  | _, .inl s => s.depth + 1
  | _, .inr s => s.depth + 1
  | _, .pair s₁ s₂ => s₁.depth + (s₂.depth + 2)

/-- The older slots inside a shape's elimination. -/
def Shape.elimWk : {R : Ty α} → (s : Shape R) → {m : Nat} → (Δ : BoundCtx (Ty α) m) →
    BoundCtx.Renaming Δ (s.elimCtx Δ).2
  | _, .atom _, _, Δ => .id Δ
  | _, .unit, _, Δ => .id Δ
  | _, @Shape.inl _ A _ s, _, Δ => (BoundCtx.Renaming.succ Δ A).comp (s.elimWk (Δ.snoc A))
  | _, @Shape.inr _ _ B s, _, Δ => (BoundCtx.Renaming.succ Δ B).comp (s.elimWk (Δ.snoc B))
  | _, @Shape.pair _ A B s₁ s₂, _, Δ =>
    (((BoundCtx.Renaming.succ Δ A).comp (BoundCtx.Renaming.succ (Δ.snoc A) B)).comp
      (s₂.elimWk ((Δ.snoc A).snoc B))).comp (s₁.elimWk _)

/-- Lift a renaming through a shape's elimination binders. -/
def Shape.elimLift : {R : Ty α} → (s : Shape R) → {m m' : Nat} → {Δ : BoundCtx (Ty α) m} →
    {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' →
    BoundCtx.Renaming (s.elimCtx Δ).2 (s.elimCtx Δ').2
  | _, .atom _, _, _, _, _, f => f
  | _, .unit, _, _, _, _, f => f
  | _, @Shape.inl _ A _ s, _, _, _, _, f => s.elimLift (f.up A)
  | _, @Shape.inr _ _ B s, _, _, _, _, f => s.elimLift (f.up B)
  | _, @Shape.pair _ A B s₁ s₂, _, _, _, _, f => s₁.elimLift (s₂.elimLift ((f.up A).up B))

/-- The slot of the first component of a pair, inside the second component's
elimination. -/
abbrev pairFst {A B : Ty α} (s₂ : Shape B) {m : Nat} (Δ : BoundCtx (Ty α) m) :
    Fin (s₂.elimCtx ((Δ.snoc A).snoc B)).1 :=
  (s₂.elimWk ((Δ.snoc A).snoc B)).toFun 1

theorem pairFst_typed {A B : Ty α} (s₂ : Shape B) {m : Nat} (Δ : BoundCtx (Ty α) m) :
    (s₂.elimCtx ((Δ.snoc A).snoc B)).2.get (pairFst s₂ Δ) = A :=
  (s₂.elimWk ((Δ.snoc A).snoc B)).typed 1

/-- Where the slots of a shape's extension sit in its elimination: the older
slots through `r`, the fresh atoms at the eliminated atom slots (the
scrutinee `i` itself for an atom). -/
def Shape.elimRen : {R : Ty α} → (s : Shape R) → {n m : Nat} → {Γ₀' : BoundCtx (Ty α) n} →
    {Δ : BoundCtx (Ty α) m} → BoundCtx.Renaming Γ₀' Δ → (i : Fin m) → Δ.get i = R →
    BoundCtx.Renaming (s.extend Γ₀').2 (s.elimCtx Δ).2
  | _, .atom _, _, _, _, _, r, i, hi => ⟨Fin.cases i r.toFun, Fin.cases hi (fun j => r.typed j)⟩
  | _, .unit, _, _, _, _, r, _, _ => r
  | _, @Shape.inl _ A _ s, _, _, _, Δ, r, _, _ =>
    s.elimRen (r.comp (BoundCtx.Renaming.succ Δ A)) 0 rfl
  | _, @Shape.inr _ _ B s, _, _, _, Δ, r, _, _ =>
    s.elimRen (r.comp (BoundCtx.Renaming.succ Δ B)) 0 rfl
  | _, @Shape.pair _ A B s₁ s₂, _, _, _, Δ, r, _, _ =>
    s₁.elimRen (s₂.elimRen ((r.comp (BoundCtx.Renaming.succ Δ A)).comp
      (BoundCtx.Renaming.succ (Δ.snoc A) B)) 0 rfl) (pairFst s₂ Δ) (pairFst_typed s₂ Δ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- **Eliminate the reply in slot `i`** and continue with the term of its shape. -/
def elimAt : (X : Ty α) → {m : Nat} → (Δ : BoundCtx (Ty α) m) → Fin m →
    ((s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1) → Tm Empty Σ' m
  | .base a, _, _, _, k => k (.atom a)
  | .unit, _, _, _, k => k .unit
  | .empty, _, _, i, _ => .abort (.bv i)
  | .coprod A B, _, Δ, i, k =>
    .case (.bv i) (elimAt A (Δ.snoc A) 0 (fun s => k (.inl s)))
      (elimAt B (Δ.snoc B) 0 (fun s => k (.inr s)))
  | .product A B, _, Δ, i, k =>
    .let₂ (.bv i) (elimAt B ((Δ.snoc A).snoc B) 0 (fun s₂ =>
      elimAt A (s₂.elimCtx ((Δ.snoc A).snoc B)).2 (pairFst s₂ Δ) (fun s₁ => k (.pair s₁ s₂))))

/-- The derivation of an elimination. -/
def elimDer {A : Ty α} : (X : Ty α) → {m : Nat} → (Δ : BoundCtx (Ty α) m) → (i : Fin m) →
    Δ.get i = X → {k : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1} →
    ((s : Shape X) → Derivation Σ' Γ₀ (s.elimCtx Δ).2 (k s) A) →
    Derivation Σ' Γ₀ Δ (elimAt X Δ i k) A
  | .base a, _, _, _, _, _, dk => dk (.atom a)
  | .unit, _, _, _, _, _, dk => dk .unit
  | .empty, _, _, i, hi, _, _ => .abort (varDerivation i hi)
  | .coprod X Y, _, Δ, i, hi, _, dk =>
    .case (varDerivation i hi) (elimDer X (Δ.snoc X) 0 rfl (fun s => dk (.inl s)))
      (elimDer Y (Δ.snoc Y) 0 rfl (fun s => dk (.inr s)))
  | .product X Y, _, Δ, i, hi, _, dk =>
    .let₂ (varDerivation i hi) (elimDer Y ((Δ.snoc X).snoc Y) 0 rfl (fun s₂ =>
      elimDer X (s₂.elimCtx ((Δ.snoc X).snoc Y)).2 (pairFst s₂ Δ) (pairFst_typed s₂ Δ)
        (fun s₁ => dk (.pair s₁ s₂))))

/-! ## The trees -/

/-- Request/test trees whose request bodies are built from their reply shapes. -/
inductive BTree (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Type where
  | leaf {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
      {t : Tm Empty (TSig G gsrc gtrg K P src trg a₀) n}
      (d : Derivation (TSig G gsrc gtrg K P src trg a₀) Γ₀ Γ t A) :
      BTree G gsrc gtrg K P src trg a₀ Γ A
  | test {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (i : Fin n) (hi : Γ.get i = .base a₀)
      (L R : BTree G gsrc gtrg K P src trg a₀ Γ A) : BTree G gsrc gtrg K P src trg a₀ Γ A
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p : P k)
      (v : Free (TSig G gsrc gtrg K P src trg a₀) false Γ (src k))
      (next : (s : Shape (trg k)) → BTree G gsrc gtrg K P src trg a₀ (s.extend Γ).2 A) :
      BTree G gsrc gtrg K P src trg a₀ Γ A

local notation "BT" => BTree G gsrc gtrg K P src trg a₀

namespace BTree

/-- The renaming of a shape's continuation into the request body. -/
abbrev contRen {n : Nat} {Γ : BoundCtx (Ty α) n} {R : Ty α} (s : Shape R) :
    BoundCtx.Renaming (s.extend Γ).2 (s.elimCtx (Γ.snoc R)).2 :=
  s.elimRen (BoundCtx.Renaming.succ Γ R) 0 rfl

/-- The term of a tree. -/
def term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → BT Γ A → Tm Empty Σ' n
  | _, _, _, .leaf (t := t) _ => t
  | _, _, _, .test i _ L R => .case (.op TSig.test (.bv i)) L.term.lift R.term.lift
  | _, Γ, _, .req k p v next => .let₁ (.op (TSig.eprim k p) v.term)
      (elimAt (trg k) (Γ.snoc (trg k)) 0 (fun s => (next s).term.rename (contRen s).toFun))

/-- The derivation of the term. -/
def termDer : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : BT Γ A) →
    Derivation Σ' Γ₀ Γ T.term A
  | _, _, _, .leaf d => d
  | _, _, _, .test i hi L R => .case (.op (f := (TSig.test : Σ')) (varDerivation i hi))
      (L.termDer.lift (B := .unit)) (R.termDer.lift (B := .unit))
  | _, Γ, _, .req k p v next => .let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation)
      (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl (fun s => (next s).termDer.rename (contRen s)))

/-- Resolve every test of the slot `x` to its branch `b`, through requests: in
each reply continuation `x` sits at its weakened slot. -/
def pruneSlot : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → Fin n → Bool → BT Γ A → BT Γ A
  | _, _, _, _, _, .leaf d => .leaf d
  | _, _, _, x, b, .test i hi L R =>
    if i = x then (if b then pruneSlot x b L else pruneSlot x b R)
    else .test i hi (pruneSlot x b L) (pruneSlot x b R)
  | _, Γ, _, x, b, .req k p v next =>
    .req k p v (fun s => pruneSlot ((s.weaken Γ).toFun x) b (next s))

/-- Every leaf is syntactically test-free. -/
def TLeaves : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → BT Γ A → Prop
  | _, _, _, .leaf (t := t) _ => TFree t
  | _, _, _, .test _ _ L R => L.TLeaves ∧ R.TLeaves
  | _, _, _, .req _ _ _ next => ∀ s, (next s).TLeaves

/-- No test, anywhere, is on a slot satisfying `Pk` (transported into each
reply continuation). -/
def TAvoid : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (Fin n → Prop) → BT Γ A → Prop
  | _, _, _, _, .leaf _ => True
  | _, _, _, Pk, .test i _ L R => ¬ Pk i ∧ L.TAvoid Pk ∧ R.TAvoid Pk
  | _, Γ, _, Pk, .req _ _ _ next =>
    ∀ s, (next s).TAvoid (fun j => ∃ i, (s.weaken Γ).toFun i = j ∧ Pk i)

/-- The number of nodes, summing the continuations of every reply shape. -/
def size : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → BT Γ A → Nat
  | _, _, _, .leaf _ => 1
  | _, _, _, .test _ _ L R => L.size + R.size + 1
  | _, _, _, .req k _ _ next => ((Shape.all (trg k)).map (fun s => (next s).size)).sum + 1

end BTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
