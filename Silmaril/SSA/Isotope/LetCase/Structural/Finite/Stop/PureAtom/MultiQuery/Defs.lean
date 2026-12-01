module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs

/-! # Binding a finite list of fixed declared-pure queries

A `Query Φ Δ` is an operator together with a symbolic argument over `Δ`. Its
key is fixed: the argument does not mention earlier answers.

- `answerCtx Δ q` extends `Δ` by one slot per query in the list `q`. Query
  `0` is bound first and so is the oldest new slot.
- `bindQueries q body` binds the queries in order, each by `let`, and then
  runs `body` over `answerCtx Δ q`. Each argument is weakened past the
  earlier answers (`answerWeaken`).
- `answerEnv ρ q v` extends an environment by the answers `v`.
- `swapTwo` exchanges the two newest slots and `mergeTwo` identifies them.

Two queries with equal operators and equal symbolic arguments are the same
query. Distinct symbolic arguments may still evaluate to equal values in some
environment, for example when two atom slots hold the same atom.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A query with a fixed symbolic argument over `Δ`. -/
structure Query (Φ : Type) [HasTy Φ (Ty α)] {n : Nat} (Δ : BoundCtx (Ty α) n) where
  op : Φ
  arg : Symbol Δ (instrSrc (τ := Ty α) op)

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- The context after binding every query of the list, oldest first. -/
def answerCtx (Δ : BoundCtx (Ty α) n) :
    {k : Nat} → (Fin k → Query Φ Δ) → BoundCtx (Ty α) (n + k)
  | 0, _ => Δ
  | k + 1, q => (answerCtx Δ (fun i : Fin k => q i.castSucc)).snoc
      (instrTrg (τ := Ty α) (q (Fin.last k)).op)

/-- The original slots inside the answer context. -/
def answerWeaken (Δ : BoundCtx (Ty α) n) :
    {k : Nat} → (q : Fin k → Query Φ Δ) → BoundCtx.Renaming Δ (answerCtx Δ q)
  | 0, _ => .id Δ
  | k + 1, q => (answerWeaken Δ (fun i : Fin k => q i.castSucc)).comp (.succ _ _)

/-- Bind the queries in order, then continue with `body`. -/
def bindQueries : {k : Nat} → (q : Fin k → Query Φ Δ) → Tm Empty Φ (n + k) → Tm Empty Φ n
  | 0, _, body => body
  | k + 1, q, body => bindQueries (fun i : Fin k => q i.castSucc)
      (.let₁ (.op (q (Fin.last k)).op
        (((q (Fin.last k)).arg.rename (answerWeaken Δ (fun i : Fin k => q i.castSucc))).term))
        body)

def bindDerivation : {k : Nat} → (q : Fin k → Query Φ Δ) → {body : Tm Empty Φ (n + k)} →
    {D : Ty α} → Derivation Φ Γ₀ (answerCtx Δ q) body D →
      Derivation Φ Γ₀ Δ (bindQueries q body) D
  | 0, _, _, _, d => d
  | k + 1, q, _, _, d => bindDerivation (fun i : Fin k => q i.castSucc)
      (.let₁ (.op ((q (Fin.last k)).arg.rename
        (answerWeaken Δ (fun i : Fin k => q i.castSucc))).derivation) d)

/-- Extend an environment by one answer per query. -/
def answerEnv (ρ : Isotope.Semantics.BoundEnv (CVal α Φ) Δ) :
    {k : Nat} → (q : Fin k → Query Φ Δ) →
      ((i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (q i).op)) →
        Isotope.Semantics.BoundEnv (CVal α Φ) (answerCtx Δ q)
  | 0, _, _ => ρ
  | k + 1, q, v => (answerEnv ρ (fun i : Fin k => q i.castSucc) (fun i => v i.castSucc)).snoc
      (v (Fin.last k))

/-- Exchange the two newest slots. -/
def swapTwo (n : Nat) : Fin (n + 2) → Fin (n + 2) := Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

/-- Identify the two newest slots. -/
def mergeTwo (n : Nat) : Fin (n + 2) → Fin (n + 1) := Fin.cases 0 (fun i => i)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
