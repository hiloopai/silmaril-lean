module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs

/-! # Programs in administrative normal form over pure argument expressions

`PExpr` gives one structural witness per node of a pure argument
expression: variables, unit and declared-pure calls nested to any depth,
e.g. `s(s(s0(x)))`. Each call may return a product-generated type (an
application node) or a sum (a test), as `PureShaped` requires.

`AProg` gives one structural witness per node of a program: a return of a
pure expression, a pure bind `let y = e in k`, a product destructuring
`let (a, b) = e in k`, a request `r ← g(e); k` with any reply type, and a
pure test `case f(e) of inl x ⇒ l | inr y ⇒ r` with any payload types. No
witness is indexed by shapes: the shapes of sums, payloads and replies are
enumerated by the compiler (`ANFProofs.compile`).

Not covered by these grammars: pure `let`, `case`, pairs and injections
inside argument expressions, `abort`, and returns that are not argument
expressions (`DispSrc` covers several of these with per-shape witnesses).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Tm)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Pure argument expressions: variables, unit and nested declared-pure calls. -/
inductive PExpr (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | var {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) : PExpr pe Γ (Γ.get i) (.bv i)
  | unit {n : Nat} {Γ : BoundCtx (Ty α) n} : PExpr pe Γ .unit .unit
  | call {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) {e : Tm Empty Φ n} :
      IsPure pe f → PExpr pe Γ (instrSrc (τ := Ty α) f) e → PExpr pe Γ (instrTrg (τ := Ty α) f) (.op f e)

/-- Programs in administrative normal form over pure argument expressions. -/
inductive AProg (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | ret {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} {e : Tm Empty Φ n} : PExpr pe Γ C e → AProg pe Γ C e
  | bind {n : Nat} {Γ : BoundCtx (Ty α) n} {C A : Ty α} {e : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      PExpr pe Γ A e → AProg pe (Γ.snoc A) C k → AProg pe Γ C (.let₁ e k)
  | destr {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} {e : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} :
      PExpr pe Γ (.product A B) e → AProg pe ((Γ.snoc A).snoc B) C k → AProg pe Γ C (.let₂ e k)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (g : Φ) {e : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      ¬ IsPure pe g → PExpr pe Γ (instrSrc (τ := Ty α) g) e →
      AProg pe (Γ.snoc (instrTrg (τ := Ty α) g)) C k → AProg pe Γ C (.let₁ (.op g e) k)
  | test {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} (f : Φ) {e : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : IsPure pe f → instrTrg (τ := Ty α) f = .coprod A B →
      PExpr pe Γ (instrSrc (τ := Ty α) f) e → AProg pe (Γ.snoc A) C l → AProg pe (Γ.snoc B) C r →
        AProg pe Γ C (.case (.op f e) l r)

/-- Every declared-pure primitive returns a product-generated type or a sum. -/
def PureShaped (pe : ε) : Prop :=
  ∀ f : Φ, IsPure pe f → ProdTy (instrTrg (τ := Ty α) f) ∨ ∃ A B : Ty α, instrTrg (τ := Ty α) f = .coprod A B

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
