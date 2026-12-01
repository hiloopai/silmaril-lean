module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Defs

/-! # A surface grammar of adaptive Boolean query programs

A program runs over an atomic base context `Δ` and `h` Boolean history slots,
the answers received so far, with slot `0` the newest.

- `AExpr` is a pure argument expression. It is a symbolic constructor value
  over `Δ`, or a selection `sel j l r` that cases on history bit `j`.
- `AProg` is a program:
  - `leaf v` ends in a query-free native leaf over `Δ`;
  - `query f arg k` asks the declared-pure Boolean primitive `f` on `arg` and
    binds the answer as the new history bit;
  - `branch j l r` cases on history bit `j`.

`AProg.term` reads a program back as native `let₁` and `case` syntax.
`AProg.compile` grounds every argument under a literal history and looks the
resulting key up in an explicit key table. Starting from the empty history,
it produces a fixed-key query tree. `AProg.Covered` states that the table
lookup returns exactly the grounded query on every path.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

open LocallyNameless (Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {n : Nat}

/-- Pure argument expressions selecting symbolic values by prior bits. -/
inductive AExpr (Δ : BoundCtx (Ty α) n) (h : Nat) : Ty α → Type where
  | sym {A : Ty α} (v : Symbol Δ A) : AExpr Δ h A
  | sel {A : Ty α} (j : Fin h) (l r : AExpr Δ h A) : AExpr Δ h A

namespace AExpr

variable {Δ : BoundCtx (Ty α) n} {h : Nat} {A : Ty α}

/-- Native readback over the history slots. -/
def term : AExpr Δ h A → Tm Empty Φ (n + h)
  | .sym v => liftK h v.term
  | .sel j l r => .case (.bv (keySlot j)) l.term.lift r.term.lift

/-- The symbolic value selected by a literal history. -/
def ground (σ : Fin h → Bool) : AExpr Δ h A → Symbol Δ A
  | .sym v => v
  | .sel j l r => if σ j then l.ground σ else r.ground σ

end AExpr

/-- Adaptive Boolean query programs with query-free native leaves. -/
inductive AProg (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) (Δ : BoundCtx (Ty α) n)
    (A : Ty α) : Nat → Type where
  | leaf {h : Nat} (v : NativeLeaf Φ pe Δ A) : AProg Φ pe Δ A h
  | query {h : Nat} (f : Φ) (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = boolTy)
      (arg : AExpr Δ h (instrSrc (τ := Ty α) f)) (k : AProg Φ pe Δ A (h + 1)) : AProg Φ pe Δ A h
  | branch {h : Nat} (j : Fin h) (l r : AProg Φ pe Δ A h) : AProg Φ pe Δ A h

namespace AProg

variable {pe : ε} {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- Native readback: queries become `let₁`, branches become `case`. -/
def term : {h : Nat} → AProg Φ pe Δ A h → Tm Empty Φ (n + h)
  | _, .leaf v => liftK _ v.term
  | _, .query f _ _ arg k => .let₁ (.op f (arg.term (Φ := Φ))) k.term
  | _, .branch j l r => .case (.bv (keySlot j)) l.term.lift r.term.lift

/-- Ground each argument under the literal history and look its key up. -/
def compile {k : Nat} (idx : (f : Φ) → Symbol Δ (instrSrc (τ := Ty α) f) → Fin k) :
    {h : Nat} → (Fin h → Bool) → AProg Φ pe Δ A h → QTree k (NativeLeaf Φ pe Δ A)
  | _, _, .leaf v => .leaf v
  | _, σ, .query f _ _ arg c =>
    .node (idx f (arg.ground σ)) (c.compile idx (Fin.cons true σ))
      (c.compile idx (Fin.cons false σ))
  | _, σ, .branch j l r => if σ j then l.compile idx σ else r.compile idx σ

/-- On every path, the looked-up key is exactly the grounded query. -/
def Covered {k : Nat} (ops : Fin k → Φ)
    (args : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (ops i)))
    (idx : (f : Φ) → Symbol Δ (instrSrc (τ := Ty α) f) → Fin k) :
    {h : Nat} → (Fin h → Bool) → AProg Φ pe Δ A h → Prop
  | _, _, .leaf _ => True
  | _, σ, .query f _ _ arg c =>
    queryTerm ops args (idx f (arg.ground σ)) = .op f (arg.ground σ).term ∧
      ∀ b, c.Covered ops args idx (Fin.cons b σ)
  | _, σ, .branch j l r => if σ j then l.Covered ops args idx σ else r.Covered ops args idx σ

end AProg

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
