module

public import Silmaril.Logic.Smt.NelsonOppen.Signature
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! The input syntax and common output scope of many-sorted purification. -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {k : Nat}

/-- An equality or relational atom with arbitrary well-sorted terms as arguments. -/
inductive Atom (L : Language S) (Γ : Fin k → S) where
  | eq {s : S} (lhs rhs : EQ.Term L.toFOL.toSignature Γ s)
  | rel {n : Nat} {w : Fin n → S} (r : L.Rel n w)
      (args : ∀ j, EQ.Term L.toFOL.toSignature Γ (w j))

/-- A literal uses its atom positively when `positive` is true and negatively otherwise. -/
structure Literal (L : Language S) (Γ : Fin k → S) where
  positive : Bool
  atom : Atom L Γ

variable {L R : Language S} {Γ : Fin k → S}

/-- The direct FOL interpretation of an input atom. -/
def Atom.toFormula : Atom L Γ → FOL.Formula L.toFOL Γ
  | .eq lhs rhs => .eq lhs rhs
  | .rel r args => .rel r args

/-- The direct FOL interpretation of an input literal. -/
def Literal.toFormula (lit : Literal L Γ) : FOL.Formula L.toFOL Γ :=
  if lit.positive then lit.atom.toFormula else .not lit.atom.toFormula

/-- A list of FOL formulas interpreted conjunctively under one assignment. -/
def HoldsList {Sig : FOL.Signature} {Γ : Fin k → Sig.S} (M : FOL.Structure Sig)
    (fs : List (FOL.Formula Sig Γ)) (ρ : ∀ i, M.carrier (Γ i)) : Prop :=
  ∀ f ∈ fs, f.Holds M ρ

/-- The input is a finite conjunction of signed atoms in one common sorted scope. -/
def LiteralsHold (M : FOL.Structure L.toFOL) (input : List (Literal L Γ))
    (ρ : ∀ i, M.carrier (Γ i)) : Prop :=
  HoldsList M (input.map Literal.toFormula) ρ

/-- A scope extension inserts one new variable at index zero at each step. -/
inductive ScopeExtension (Γ : Fin k → S) : {m : Nat} → (Fin m → S) → Type
  | refl : ScopeExtension Γ Γ
  | push {m : Nat} {Δ : Fin m → S} (e : ScopeExtension Γ Δ) (s : S) : ScopeExtension Γ (Fin.cons s Δ)

namespace ScopeExtension

/-- The index of an original variable in the extended scope. -/
def old : {m : Nat} → {Δ : Fin m → S} → ScopeExtension Γ Δ → Fin k → Fin m
  | _, _, .refl, i => i
  | _, _, .push e _, i => (e.old i).succ

/-- The generated indices, most recent first. -/
def fresh : {m : Nat} → {Δ : Fin m → S} → ScopeExtension Γ Δ → List (Fin m)
  | _, _, .refl => []
  | _, _, .push e _ => 0 :: e.fresh.map Fin.succ

/-- Restriction of an assignment in the extended scope to its original scope. -/
def restrict {D : S → Type} : {m : Nat} → {Δ : Fin m → S} → ScopeExtension Γ Δ →
    (∀ i, D (Δ i)) → ∀ i, D (Γ i)
  | _, _, .refl, ρ => ρ
  | _, _, .push e _, ρ => e.restrict (fun i => ρ i.succ)

end ScopeExtension

/-- Purification shares the entire extended scope between the two side formula lists. -/
structure Purification (L R : Language S) (Γ : Fin k → S) where
  size : Nat
  scope : Fin size → S
  extension : ScopeExtension Γ scope
  left : List (FOL.Formula L.toFOL scope)
  right : List (FOL.Formula R.toFOL scope)

end Silmaril.Logic.Smt.NelsonOppen
