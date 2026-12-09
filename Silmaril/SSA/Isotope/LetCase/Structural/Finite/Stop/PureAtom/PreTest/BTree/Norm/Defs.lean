module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Ctx.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs

/-! # Normalizing a mixed syntax fragment into `BTree`s

**Recognized computations** (`isComp`, a Boolean test on the syntax) are
- value syntax (`isValue`: variables, unit, pairs and injections of values);
- the test `test(v)` and an effectful primitive `r_p(v)` applied to value
  syntax;
- `let x = M in N`, `let (x, y) = M in N` and `case M of inl x => N | inr y => N'`
  whose bound term or scrutinee `M` and whose bodies are recognized
  computations.

They have no other leaves: every computation returns a value built from the
slots, the test answers, and the reply atoms.

`normK d h σ k` (continuation-passing) sequences a recognized computation with
a continuation `k`, which receives a renaming of the context into the
current one and the **symbolic value** returned there:
- a value: `k` at the identity with its symbolic value (`evalValue`);
- `test(v)`: the test node on the atom slot of `v`, continuing with `inl ()`
  and `inr ()`;
- `r_p(v)`: the request node, continuing at each reply shape `s` with the
  shape's value over its fresh atom slots (renaming `s.weaken`);
- `let x = M in N`: normalize `M`, continuing with `N` under `x` bound to the
  returned value (let associativity);
- `let (x, y) = M in N` / `case M of …`: normalize `M`, then unpack the
  returned symbolic pair / select the branch of the returned symbolic
  injection, continuing with the body (commuting conversions).
Every computation therefore runs exactly once and in order; values are
duplicated only as symbolic values.

`BTree.norm d σ` reads a typed term `t` as a `BTree`, under an assignment `σ` of
symbolic values to the slots of `Γ`:
- `let x = M in b`, `let (x, y) = M in c`, `case M of …` with `M` a recognized
  computation: `normK` on `M`, continuing with the normal form of the body;
- anything else is a leaf: the substituted term with its substituted
  derivation (`substDer`). A leaf is **never** read as a value: an opaque
  test-free term in a bound position makes the whole `let` a leaf.

`Frag t` is the **syntactic fragment**, a predicate on the term alone defined by
the same case split: every subterm that becomes a leaf is test-free.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "BT" => BTree G gsrc gtrg K P src trg a₀

/-! ## The syntax fragment -/

/-- Value syntax: variables, unit, pairs and injections. -/
def isValue : {n : Nat} → Tm Empty Σ' n → Bool
  | _, .bv _ => true
  | _, .unit => true
  | _, .pair a b => isValue a && isValue b
  | _, .inl a => isValue a
  | _, .inr b => isValue b
  | _, .fv _ => false
  | _, .op _ _ => false
  | _, .let₁ _ _ => false
  | _, .let₂ _ _ => false
  | _, .case _ _ _ => false
  | _, .abort _ => false

/-- **Recognized computations**: values, tests and effectful primitives on
values, sequenced by `let`, `let₂` and `case`. -/
def isComp : {n : Nat} → Tm Empty Σ' n → Bool
  | _, .bv _ => true
  | _, .unit => true
  | _, .pair a b => isValue a && isValue b
  | _, .inl a => isValue a
  | _, .inr b => isValue b
  | _, .op (.prim _ _) v => isValue v
  | _, .op (.gen _) _ => false
  | _, .let₁ a b => isComp a && isComp b
  | _, .let₂ e c => isComp e && isComp c
  | _, .case e l r => isComp e && (isComp l && isComp r)
  | _, .fv _ => false
  | _, .abort _ => false

/-- **The fragment**: recognized computations may be bound, unpacked and cased
on; every other subterm is test-free. -/
def Frag : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .let₁ a b => if isComp a then Frag b else TFree a ∧ TFree b
  | _, .let₂ e c => if isComp e then Frag c else TFree e ∧ TFree c
  | _, .case e l r => if isComp e then Frag l ∧ Frag r else TFree e ∧ TFree l ∧ TFree r
  | n, .fv x => TFree (.fv x : Tm Empty Σ' n)
  | n, .bv i => TFree (.bv i : Tm Empty Σ' n)
  | _, .op f a => TFree (.op f a)
  | n, .unit => TFree (.unit : Tm Empty Σ' n)
  | _, .pair a b => TFree (.pair a b)
  | _, .inl a => TFree (.inl a)
  | _, .inr b => TFree (.inr b)
  | _, .abort a => TFree (.abort a)

/-! ## Symbolic evaluation and substitution -/

section Eval

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}

/-- Evaluate value syntax under symbolic values for its variables. -/
def evalValue (σ : Assignment Γ Δ) : {v : Tm Empty Σ' n} → {C : Ty α} →
    Derivation Σ' Γ₀ Γ v C → isValue v = true → Symbol Δ C
  | _, _, .bv, _ => σ _
  | _, _, .unit, _ => .unit
  | _, _, .pair da db, h => .pair (evalValue σ da (Bool.and_eq_true _ _ ▸ h).1)
      (evalValue σ db (Bool.and_eq_true _ _ ▸ h).2)
  | _, _, .inl da, h => .inl (evalValue σ da h)
  | _, _, .inr db, h => .inr (evalValue σ db h)
  | _, _, .fv _, h => nomatch h
  | _, _, .op _, h => nomatch h
  | _, _, .let₁ _ _, h => nomatch h
  | _, _, .let₂ _ _, h => nomatch h
  | _, _, .case _ _ _, h => nomatch h
  | _, _, .abort _, h => nomatch h

end Eval

/-- Substitute typed terms into a derivation. -/
def substDer : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Δ : BoundCtx (Ty α) m} →
    {t : Tm Empty Σ' n} → {A : Ty α} → Derivation Σ' Γ₀ Γ t A → (θ : Fin n → Tm Empty Σ' m) →
    ((i : Fin n) → Derivation Σ' Γ₀ Δ (θ i) (Γ.get i)) → Derivation Σ' Γ₀ Δ (t.bsubst θ) A
  | _, _, _, _, _, _, .fv h, _, _ => .fv h
  | _, _, _, _, _, _, .bv (ι := i), _, hθ => hθ i
  | _, _, _, _, _, _, .op da, θ, hθ => .op (substDer da θ hθ)
  | _, _, _, Δ, _, _, .let₁ (A := X) da db, θ, hθ => .let₁ (substDer da θ hθ)
      (substDer db (Tm.upSub θ) (Fin.cases (.bv (ι := 0) (β := Δ.snoc X))
        (fun i => (hθ i).rename (BoundCtx.Renaming.succ Δ X))))
  | _, _, _, _, _, _, .unit, _, _ => .unit
  | _, _, _, _, _, _, .pair da db, θ, hθ => .pair (substDer da θ hθ) (substDer db θ hθ)
  | _, _, _, Δ, _, _, .let₂ (A := X) (B := Y) da dc, θ, hθ => .let₂ (substDer da θ hθ)
      (substDer dc (Tm.upSub (Tm.upSub θ)) (Fin.cases (.bv (ι := 0) (β := (Δ.snoc X).snoc Y))
        (Fin.cases (.bv (ι := 1) (β := (Δ.snoc X).snoc Y)) (fun i =>
          ((hθ i).rename (BoundCtx.Renaming.succ Δ X)).rename
            (BoundCtx.Renaming.succ (Δ.snoc X) Y)))))
  | _, _, _, _, _, _, .inl da, θ, hθ => .inl (substDer da θ hθ)
  | _, _, _, _, _, _, .inr db, θ, hθ => .inr (substDer db θ hθ)
  | _, _, _, Δ, _, _, .case (A := X) (B := Y) de dl dr, θ, hθ => .case (substDer de θ hθ)
      (substDer dl (Tm.upSub θ) (Fin.cases (.bv (ι := 0) (β := Δ.snoc X))
        (fun i => (hθ i).rename (BoundCtx.Renaming.succ Δ X))))
      (substDer dr (Tm.upSub θ) (Fin.cases (.bv (ι := 0) (β := Δ.snoc Y))
        (fun i => (hθ i).rename (BoundCtx.Renaming.succ Δ Y))))
  | _, _, _, _, _, _, .abort da, θ, hθ => .abort (substDer da θ hθ)

/-- The assignment of a continuation at a reply shape: the older slots through
the shape's weakening, the reply as the shape's value over its fresh slots. -/
def openAssign {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m} {R : Ty α}
    (σ : Assignment Γ Δ) (s : Shape R) : Assignment (Γ.snoc R) (s.extend Δ).2 :=
  Assignment.snoc (fun i => (σ i).rename (s.weaken Δ)) (s.symbol Δ)

/-- Rename the symbolic values of an assignment. -/
def renameAssign {n m k : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) k} (σ : Assignment Γ Δ) (ρ : BoundCtx.Renaming Δ Δ') : Assignment Γ Δ' :=
  fun i => (σ i).rename ρ

/-! ## Identity assignments -/

/-- The symbolic value of an atom slot. -/
def slotSym {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) :
    (X : Ty α) → Γ.get i = X → (∃ a, X = .base a) → Symbol Γ X
  | .base a, h, _ => .var i a h
  | .unit, _, hx => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
  | .empty, _, hx => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
  | .product _ _, _, hx => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
  | .coprod _ _, _, hx => False.elim (by obtain ⟨_, h⟩ := hx; cases h)

/-- The variables of an atomic context, as symbolic values. -/
def atomAssign {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) : Assignment Γ Γ :=
  fun i => slotSym i (Γ.get i) rfl (hΓ i)

/-! ## The normalizer -/

/-- The leaf of a term: substituted, with its substituted derivation. -/
def normLeaf {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m} {t : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (σ : Assignment Γ Δ) : BT Δ A :=
  .leaf (substDer d σ.terms (fun i => (σ i).derivation))

/-- **Sequence a recognized computation with a continuation.** -/
def normK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Σ' n} → {X : Ty α} →
    Derivation Σ' Γ₀ Γ t X → isComp t = true → {m : Nat} → {Δ : BoundCtx (Ty α) m} →
    Assignment Γ Δ → {A : Ty α} →
    ({m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' → Symbol Δ' X → BT Δ' A) →
    BT Δ A
  | _, _, _, _, .bv, h, _, Δ, σ, _, k => k (.id Δ) (σ _)
  | _, _, _, _, .unit, h, _, Δ, σ, _, k => k (.id Δ) .unit
  | _, _, _, _, .pair da db, h, _, Δ, σ, _, k => k (.id Δ) (evalValue σ (.pair da db) (by simpa [isComp, isValue] using h))
  | _, _, _, _, .inl (B := B) da, h, _, Δ, σ, _, k =>
    k (.id Δ) (evalValue σ (.inl (B := B) da) (by simpa [isComp, isValue] using h))
  | _, _, _, _, .inr (A := A) db, h, _, Δ, σ, _, k =>
    k (.id Δ) (evalValue σ (.inr (A := A) db) (by simpa [isComp, isValue] using h))
  | _, _, _, _, .op (f := .prim (.inr ()) ()) dv, h, _, Δ, σ, _, k =>
    match evalValue σ dv h with
    | .var j _ hj => .test j hj (k (.id Δ) (.inl .unit)) (k (.id Δ) (.inr .unit))
  | _, _, _, _, .op (f := .prim (.inl kk) p) dv, h, _, Δ, σ, _, k =>
    .req kk p (Free.ofSymbol (evalValue σ dv h)) (fun s => k (s.weaken Δ) (s.symbol Δ))
  | _, _, _, _, .op (f := .gen _) _, h, _, _, _, _, _ => nomatch h
  | _, _, _, _, .let₁ da db, h, _, _, σ, _, k =>
    normK da (Bool.and_eq_true _ _ ▸ h).1 σ (fun ρ v =>
      normK db (Bool.and_eq_true _ _ ▸ h).2 (Assignment.snoc (renameAssign σ ρ) v)
        (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .let₂ de dc, h, _, _, σ, _, k =>
    normK de (Bool.and_eq_true _ _ ▸ h).1 σ (fun ρ v =>
      match v with
      | .pair x y => normK dc (Bool.and_eq_true _ _ ▸ h).2
          (Assignment.snoc (Assignment.snoc (renameAssign σ ρ) x) y) (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .case de dl dr, h, _, _, σ, _, k =>
    normK de (Bool.and_eq_true _ _ ▸ h).1 σ (fun ρ v =>
      match v with
      | .inl x => normK dl (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ h).2).1
          (Assignment.snoc (renameAssign σ ρ) x) (fun ρ' w => k (ρ.comp ρ') w)
      | .inr y => normK dr (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ h).2).2
          (Assignment.snoc (renameAssign σ ρ) y) (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .fv _, h, _, _, _, _, _ => nomatch h
  | _, _, _, _, .abort _, h, _, _, _, _, _ => nomatch h

/-- **The normalizer.** -/
def BTree.norm : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Σ' n} → {A : Ty α} →
    Derivation Σ' Γ₀ Γ t A → {m : Nat} → {Δ : BoundCtx (Ty α) m} → Assignment Γ Δ → BT Δ A
  | _, _, _, _, .let₁ (a := a) da db, _, _, σ =>
    if h : isComp a then
      normK da h σ (fun ρ v => BTree.norm db (Assignment.snoc (renameAssign σ ρ) v))
    else normLeaf (.let₁ da db) σ
  | _, _, _, _, .let₂ (a := e) de dc, _, _, σ =>
    if h : isComp e then
      normK de h σ (fun ρ v =>
        match v with
        | .pair x y => BTree.norm dc (Assignment.snoc (Assignment.snoc (renameAssign σ ρ) x) y))
    else normLeaf (.let₂ de dc) σ
  | _, _, _, _, .case (e := e) de dl dr, _, _, σ =>
    if h : isComp e then
      normK de h σ (fun ρ v =>
        match v with
        | .inl x => BTree.norm dl (Assignment.snoc (renameAssign σ ρ) x)
        | .inr y => BTree.norm dr (Assignment.snoc (renameAssign σ ρ) y))
    else normLeaf (.case de dl dr) σ
  | _, _, _, _, d@(.fv _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@.bv, _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.op _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@.unit, _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.pair _ _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.inl _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.inr _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.abort _), _, _, σ => normLeaf d σ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
