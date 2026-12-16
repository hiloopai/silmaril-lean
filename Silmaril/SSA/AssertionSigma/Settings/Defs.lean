module

public import Silmaril.SSA.AssertionSigma.Representation.Thms
public import Silmaril.SSA.Krishnaswami.Nom.Support.Thms
public import Mathlib.Computability.Halting
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-! # Order, names and codes in Neel Krishnaswami's `lab-sigma.md` §§2, 5–6 -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

open scoped Pointwise
open _root_.SSA.Nom

variable {Y Atom : Type*}

/-- All upward-closed observations. -/
def upper (Y : Type*) [Preorder Y] : Tests Y := {U | IsUpperSet U}

/-- The transformer testing whether an upper set of naturals is inhabited. -/
def atInfinity (Q : Set ℕ) : Set Unit := {_x | Q.Nonempty}

/-- Tests supported by a *fixed* set of names. -/
def supported [MulAction (FinPerm Atom) Y] (S : Set Atom) : Tests Y :=
  {Q | Supports S Q}

/-- Take the union over all finite supports. -/
def nominal (Atom Y : Type*) [Nominal Atom Y] : Tests Y :=
  {Q | ∃ S : Finset Atom, Q ∈ supported (S : Set Atom)}

/-- Observations on an effective coding, with positive semidecision. -/
def enumerable (Y : Type*) [Primcodable Y] : Tests Y := {Q | REPred (· ∈ Q)}

end Silmaril.SSA.AssertionSigma
