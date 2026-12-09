module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Defs

/-! # Source terms with compound pure payloads

`DispComp` and `DispSrc` are `ShapeComp` and `ShapeSrc` with the two pure
forms generalized to summands of any finite type:
- `case f(s) of inl x ⇒ l | inr y ⇒ r`, for a declared-pure `f : A + B`,
  with a witness for `l` (resp. `r`) at every shape opening of `x` (resp.
  `y`), so the branches may destructure, re-test and pass on the payload;
- `let q = f(s) in k`, with a witness for `k` at every shape opening of the
  whole result `q : A + B`; `k` may inspect `q` or use it whole (for
  instance send it), where an opening reads it as the reconstructed tagged
  shape value.
Request arguments are canonical symbolic values (`Free`): constructors over
variables and atom projections of declared-pure product-valued calls, e.g.
`send(f(x))`; a pure bind `y ← f(x); k` is a `beta` step to `k[f(x)/y]`, and a
destructuring `let (a, b) = f(v) in k` of a product-valued pure call is
`pureLet₂`, read at the call's projections (`Free.call`, `Free.unpair`).
A pure subterm in any position, e.g. a sum-valued call nested in an argument
or key (`send(test(x))`), is lifted to a `let` by `unbeta`, so that it is
inspected by `pureBind` at every shape.
No tree, equation or replay proof is supplied: each witness is a typing
derivation and witnesses for the openings.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (HasType Pure Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Returning computations with shape requests and dispatched pure tests. -/
inductive DispComp (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | ret {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (v : Symbol Γ A) : DispComp pe Γ A v.term
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (f : Φ) (a : Free Φ pe Γ (instrSrc (τ := Ty α) f))
      {A₁ B₁ : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A₁ B₁) {l r : Tm Empty Φ (n + 1)} :
      IsPure pe f → HasType Φ Γ₀ (Γ.snoc A₁) l A → HasType Φ Γ₀ (Γ.snoc B₁) r A →
      (∀ sh : Shape A₁, DispComp pe (sh.extend Γ).2 A (sh.open Γ l)) →
      (∀ sh : Shape B₁, DispComp pe (sh.extend Γ).2 A (sh.open Γ r)) →
        DispComp pe Γ A (.case (.op f a.term) l r)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (g : Φ) (a : Free Φ pe Γ (instrSrc (τ := Ty α) g))
      {k : Tm Empty Φ (n + 1)} : ¬ IsPure pe g →
      HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) k A →
      (∀ sh : Shape (instrTrg (τ := Ty α) g), DispComp pe (sh.extend Γ).2 A (sh.open Γ k)) →
        DispComp pe Γ A (.let₁ (.op g a.term) k)
  | beta {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ : Ty α} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      Pure pe a → HasType Φ Γ₀ Γ a A₁ → HasType Φ Γ₀ (Γ.snoc A₁) b A →
        DispComp pe Γ A (Tm.instantiate b a) → DispComp pe Γ A (.let₁ a b)
  | caseInl {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ B₁ : Ty α} {a : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : HasType Φ Γ₀ Γ a A₁ → HasType Φ Γ₀ (Γ.snoc A₁) l A →
      HasType Φ Γ₀ (Γ.snoc B₁) r A → DispComp pe Γ A (.let₁ a l) → DispComp pe Γ A (.case (.inl a) l r)
  | caseInr {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ B₁ : Ty α} {a : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : HasType Φ Γ₀ Γ a B₁ → HasType Φ Γ₀ (Γ.snoc A₁) l A →
      HasType Φ Γ₀ (Γ.snoc B₁) r A → DispComp pe Γ A (.let₁ a r) → DispComp pe Γ A (.case (.inr a) l r)
  | pairLet {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ B₁ : Ty α} {a b : Tm Empty Φ n}
      {k : Tm Empty Φ (n + 2)} : HasType Φ Γ₀ Γ a A₁ → HasType Φ Γ₀ Γ b B₁ →
      HasType Φ Γ₀ ((Γ.snoc A₁).snoc B₁) k A → DispComp pe Γ A (.let₁ a (.let₁ (Tm.lift b) k)) →
        DispComp pe Γ A (.let₂ (.pair a b) k)
  | bind {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ : Ty α} {m : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      DispComp pe Γ A₁ m → HasType Φ Γ₀ (Γ.snoc A₁) k A →
      (∀ sh : Shape A₁, DispComp pe (sh.extend Γ).2 A (sh.open Γ k)) → DispComp pe Γ A (.let₁ m k)
  | op {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (a : Free Φ pe Γ (instrSrc (τ := Ty α) g)) :
      ¬ IsPure pe g → DispComp pe Γ (instrTrg (τ := Ty α) g) (.op g a.term)
  | pureBind {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (f : Φ) (a : Free Φ pe Γ (instrSrc (τ := Ty α) f))
      {A₁ B₁ : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A₁ B₁) {k : Tm Empty Φ (n + 1)} :
      IsPure pe f → HasType Φ Γ₀ (Γ.snoc (.coprod A₁ B₁)) k A →
      (∀ sh : Shape (.coprod A₁ B₁), DispComp pe (sh.extend Γ).2 A (sh.open Γ k)) →
        DispComp pe Γ A (.let₁ (.op f a.term) k)
  | pureReuse {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {K : Tm Empty Φ (n + 2)} : IsPure pe f →
      HasType Φ Γ₀ ((Γ.snoc (instrTrg (τ := Ty α) f)).snoc (instrTrg (τ := Ty α) f)) K A →
      DispComp pe Γ A (.let₁ (.op f s.term) (K.instantiate (.bv 0))) →
        DispComp pe Γ A (.let₁ (.op f s.term) (K.instantiate (Tm.op f s.term).lift))
  | pureLet₂ {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ B₁ : Ty α} (f : Φ) (hf : IsPure pe f)
      (prod : ProdTy (instrTrg (τ := Ty α) f)) (htrg : instrTrg (τ := Ty α) f = .product A₁ B₁)
      (v : Free Φ pe Γ (instrSrc (τ := Ty α) f)) {k : Tm Empty Φ (n + 2)} :
      HasType Φ Γ₀ ((Γ.snoc A₁).snoc B₁) k A →
      DispComp pe Γ A (k.bsubst (Fin.cases (htrg ▸ Free.call f hf prod v).unpair.2.term
        (Fin.cases (htrg ▸ Free.call f hf prod v).unpair.1.term Tm.bv))) →
        DispComp pe Γ A (.let₂ (.op f v.term) k)
  | abort {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {m : Tm Empty Φ n} :
      DispComp pe Γ .empty m → DispComp pe Γ A (.abort m)
  | dead {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {t : Tm Empty Φ n} (i : Fin n) :
      Γ.get i = .empty → HasType Φ Γ₀ Γ t A → DispComp pe Γ A t

/-- Source terms that compile to uniformly dispatched shape trees. -/
inductive DispSrc (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | ret {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} {t : Tm Empty Φ n} : HasType Φ Γ₀ Γ t C →
      Pure pe t → ProdCalls (α := α) pe t → DispSrc pe Γ C t
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (f : Φ) (a : Free Φ pe Γ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) {l r : Tm Empty Φ (n + 1)} :
      IsPure pe f → HasType Φ Γ₀ (Γ.snoc A) l C → HasType Φ Γ₀ (Γ.snoc B) r C →
      (∀ sh : Shape A, DispSrc pe (sh.extend Γ).2 C (sh.open Γ l)) →
      (∀ sh : Shape B, DispSrc pe (sh.extend Γ).2 C (sh.open Γ r)) →
        DispSrc pe Γ C (.case (.op f a.term) l r)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (g : Φ) (a : Free Φ pe Γ (instrSrc (τ := Ty α) g))
      {k : Tm Empty Φ (n + 1)} : ¬ IsPure pe g →
      HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) k C →
      (∀ sh : Shape (instrTrg (τ := Ty α) g), DispSrc pe (sh.extend Γ).2 C (sh.open Γ k)) →
        DispSrc pe Γ C (.let₁ (.op g a.term) k)
  | beta {n : Nat} {Γ : BoundCtx (Ty α) n} {C A : Ty α} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      Pure pe a → HasType Φ Γ₀ Γ a A → HasType Φ Γ₀ (Γ.snoc A) b C →
        DispSrc pe Γ C (Tm.instantiate b a) → DispSrc pe Γ C (.let₁ a b)
  | caseInl {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} {a : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : HasType Φ Γ₀ Γ a A → HasType Φ Γ₀ (Γ.snoc A) l C →
      HasType Φ Γ₀ (Γ.snoc B) r C → DispSrc pe Γ C (.let₁ a l) → DispSrc pe Γ C (.case (.inl a) l r)
  | caseInr {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} {a : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : HasType Φ Γ₀ Γ a B → HasType Φ Γ₀ (Γ.snoc A) l C →
      HasType Φ Γ₀ (Γ.snoc B) r C → DispSrc pe Γ C (.let₁ a r) → DispSrc pe Γ C (.case (.inr a) l r)
  | pairLet {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} {a b : Tm Empty Φ n}
      {k : Tm Empty Φ (n + 2)} : HasType Φ Γ₀ Γ a A → HasType Φ Γ₀ Γ b B →
      HasType Φ Γ₀ ((Γ.snoc A).snoc B) k C → DispSrc pe Γ C (.let₁ a (.let₁ (Tm.lift b) k)) →
        DispSrc pe Γ C (.let₂ (.pair a b) k)
  | bind {n : Nat} {Γ : BoundCtx (Ty α) n} {C A : Ty α} {m : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      DispComp pe Γ A m → HasType Φ Γ₀ (Γ.snoc A) k C →
      (∀ sh : Shape A, DispSrc pe (sh.extend Γ).2 C (sh.open Γ k)) → DispSrc pe Γ C (.let₁ m k)
  | pureBind {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (f : Φ) (a : Free Φ pe Γ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) {k : Tm Empty Φ (n + 1)} :
      IsPure pe f → HasType Φ Γ₀ (Γ.snoc (.coprod A B)) k C →
      (∀ sh : Shape (.coprod A B), DispSrc pe (sh.extend Γ).2 C (sh.open Γ k)) →
        DispSrc pe Γ C (.let₁ (.op f a.term) k)
  | pureReuse {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {K : Tm Empty Φ (n + 2)} : IsPure pe f →
      HasType Φ Γ₀ ((Γ.snoc (instrTrg (τ := Ty α) f)).snoc (instrTrg (τ := Ty α) f)) K C →
      DispSrc pe Γ C (.let₁ (.op f s.term) (K.instantiate (.bv 0))) →
        DispSrc pe Γ C (.let₁ (.op f s.term) (K.instantiate (Tm.op f s.term).lift))
  | pureLet₂ {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} (f : Φ) (hf : IsPure pe f)
      (prod : ProdTy (instrTrg (τ := Ty α) f)) (htrg : instrTrg (τ := Ty α) f = .product A B)
      (v : Free Φ pe Γ (instrSrc (τ := Ty α) f)) {k : Tm Empty Φ (n + 2)} :
      HasType Φ Γ₀ ((Γ.snoc A).snoc B) k C →
      DispSrc pe Γ C (k.bsubst (Fin.cases (htrg ▸ Free.call f hf prod v).unpair.2.term
        (Fin.cases (htrg ▸ Free.call f hf prod v).unpair.1.term Tm.bv))) →
        DispSrc pe Γ C (.let₂ (.op f v.term) k)
  | unbeta {n : Nat} {Γ : BoundCtx (Ty α) n} {C A : Ty α} {e : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      Pure pe e → HasType Φ Γ₀ Γ e A → HasType Φ Γ₀ (Γ.snoc A) k C →
        DispSrc pe Γ C (.let₁ e k) → DispSrc pe Γ C (Tm.instantiate k e)
  | abort {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} {m : Tm Empty Φ n} :
      DispComp pe Γ .empty m → DispSrc pe Γ C (.abort m)
  | dead {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} {t : Tm Empty Φ n} (i : Fin n) :
      Γ.get i = .empty → HasType Φ Γ₀ Γ t C → DispSrc pe Γ C t

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
