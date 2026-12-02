module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs

/-! # Programs in administrative normal form over pure argument expressions

`PExpr` gives one structural witness per node of a pure argument
expression: variables, unit, pairs, injections, `let`, `let₂`, `case`,
`abort` and declared-pure calls nested to any depth, e.g. `s(s(s0(x)))` or
`case s0(x) of inl _ ⇒ (x, x) | inr _ ⇒ …`; every typed pure term has one
(`PExpr.of_typed`). Each call may return a product-generated type (an
application node) or a sum (a test), as `PureShaped` requires.

`AProg` gives one structural witness per node of a program: a return of a
pure expression, a pure bind `let y = e in k`, a product destructuring
`let (a, b) = e in k`, a request `r ← g(e); k` with any reply type, and a
pure test `case f(e) of inl x ⇒ l | inr y ⇒ r` with any payload types. No
witness is indexed by shapes: the shapes of sums, payloads and replies are
enumerated by the compiler (`ANFProofs.compile`).

Not covered by these grammars: effectful requests inside argument
expressions, and returns that are not pure expressions.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Tm)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Pure argument expressions, one constructor per typing rule. -/
inductive PExpr (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | var {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) : PExpr pe Γ (Γ.get i) (.bv i)
  | unit {n : Nat} {Γ : BoundCtx (Ty α) n} : PExpr pe Γ .unit .unit
  | call {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) {e : Tm Empty Φ n} :
      IsPure pe f → PExpr pe Γ (instrSrc (τ := Ty α) f) e → PExpr pe Γ (instrTrg (τ := Ty α) f) (.op f e)
  | pair {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {a b : Tm Empty Φ n} :
      PExpr pe Γ A a → PExpr pe Γ B b → PExpr pe Γ (.product A B) (.pair a b)
  | inl {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {a : Tm Empty Φ n} :
      PExpr pe Γ A a → PExpr pe Γ (.coprod A B) (.inl a)
  | inr {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {b : Tm Empty Φ n} :
      PExpr pe Γ B b → PExpr pe Γ (.coprod A B) (.inr b)
  | let₁ {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      PExpr pe Γ A a → PExpr pe (Γ.snoc A) B b → PExpr pe Γ B (.let₁ a b)
  | let₂ {n : Nat} {Γ : BoundCtx (Ty α) n} {A B D : Ty α} {a : Tm Empty Φ n} {c : Tm Empty Φ (n + 2)} :
      PExpr pe Γ (.product A B) a → PExpr pe ((Γ.snoc A).snoc B) D c → PExpr pe Γ D (.let₂ a c)
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} {A B D : Ty α} {e : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} :
      PExpr pe Γ (.coprod A B) e → PExpr pe (Γ.snoc A) D l → PExpr pe (Γ.snoc B) D r →
        PExpr pe Γ D (.case e l r)
  | abort {n : Nat} {Γ : BoundCtx (Ty α) n} {D : Ty α} {a : Tm Empty Φ n} :
      PExpr pe Γ .empty a → PExpr pe Γ D (.abort a)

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

/-- Expressions with requests in sequenced positions: a call's argument
(`bindOp`), a `let`'s bound term (`bindLet`), a `let₂`'s scrutinee
(`bindPair`) and a `case`'s scrutinee (`bindCase`); constructors and `abort`
take pure expressions (`PExpr`). Effectful constructor arguments are first
sequenced out by `ctorLift`. -/
inductive EExpr (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | pure {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {e : Tm Empty Φ n} : PExpr pe Γ A e → EExpr pe Γ A e
  | op {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) {e : Tm Empty Φ n} :
      EExpr pe Γ (instrSrc (τ := Ty α) f) e → EExpr pe Γ (instrTrg (τ := Ty α) f) (.op f e)
  | let₁ {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      EExpr pe Γ A a → EExpr pe (Γ.snoc A) B b → EExpr pe Γ B (.let₁ a b)
  | let₂ {n : Nat} {Γ : BoundCtx (Ty α) n} {A B D : Ty α} {a : Tm Empty Φ n} {c : Tm Empty Φ (n + 2)} :
      EExpr pe Γ (.product A B) a → EExpr pe ((Γ.snoc A).snoc B) D c → EExpr pe Γ D (.let₂ a c)
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} {A B D : Ty α} {e : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} :
      EExpr pe Γ (.coprod A B) e → EExpr pe (Γ.snoc A) D l → EExpr pe (Γ.snoc B) D r →
        EExpr pe Γ D (.case e l r)

/-- Constructor and `abort` arguments are pure; elsewhere requests may occur. -/
def CtorPure (pe : ε) : {n : Nat} → Tm Empty Φ n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op _ a => CtorPure pe a
  | _, .let₁ a b => CtorPure pe a ∧ CtorPure pe b
  | _, .let₂ a c => CtorPure pe a ∧ CtorPure pe c
  | _, .case e l r => CtorPure pe e ∧ CtorPure pe l ∧ CtorPure pe r
  | _, .pair a b => LocallyNameless.Pure pe a ∧ LocallyNameless.Pure pe b
  | _, .inl a => LocallyNameless.Pure pe a
  | _, .inr b => LocallyNameless.Pure pe b
  | _, .abort a => LocallyNameless.Pure pe a

/-- Sequence every constructor and `abort` argument out, left to right:
`(a, b)` becomes `let x = a in let y = b in (x, y)`, `inl a` becomes
`let x = a in inl x`, and `abort a` becomes `let x = a in abort x`. -/
def ctorLift : {n : Nat} → Tm Empty Φ n → Tm Empty Φ n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .unit => .unit
  | _, .op f a => .op f (ctorLift a)
  | _, .let₁ a b => .let₁ (ctorLift a) (ctorLift b)
  | _, .let₂ a c => .let₂ (ctorLift a) (ctorLift c)
  | _, .case e l r => .case (ctorLift e) (ctorLift l) (ctorLift r)
  | _, .pair a b => .let₁ (ctorLift a) (.let₁ (ctorLift b).lift (.pair (.bv 1) (.bv 0)))
  | _, .inl a => .let₁ (ctorLift a) (.inl (.bv 0))
  | _, .inr b => .let₁ (ctorLift b) (.inr (.bv 0))
  | _, .abort a => .let₁ (ctorLift a) (.abort (.bv 0))

/-- Every declared-pure primitive returns a product-generated type or a sum. -/
def PureShaped (pe : ε) : Prop :=
  ∀ f : Φ, IsPure pe f → ProdTy (instrTrg (τ := Ty α) f) ∨ ∃ A B : Ty α, instrTrg (τ := Ty α) f = .coprod A B

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
