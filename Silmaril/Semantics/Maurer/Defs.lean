module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Lattice.Disjoint

/-! Maurer operations on a logical cell space, following W. D. Maurer,
"A Theory of Computer Instructions", JACM 13(2), 1966, pp. 226–235. -/

@[expose] public section

namespace Silmaril.Semantics.Maurer

abbrev State (M B : Type) := M → B
abbrev Op (M B : Type) := State M B → State M B
abbrev Test (M B : Type) := State M B → Bool

variable {M M' B : Type}

def OutputRegion (op : Op M B) : Set M := {m | ∃ s, op s m ≠ s m}

def InputRegion (op : Op M B) : Set M :=
  {m | ∃ s₁ s₂, (∀ x, x ≠ m → s₁ x = s₂ x) ∧
    ∃ y ∈ OutputRegion op, op s₁ y ≠ op s₂ y}

def AgreesOn (s t : State M B) (I : Set M) : Prop := ∀ m ∈ I, s m = t m

structure RespectsFootprint (op : Op M B) (I O : Set M) : Prop where
  frame : ∀ s m, m ∉ O → op s m = s m
  depends : ∀ ⦃s t⦄, AgreesOn s t I → AgreesOn (op s) (op t) O

def TestFootprint (p : Test M B) (I : Set M) : Prop :=
  ∀ ⦃s t⦄, AgreesOn s t I → p s = p t

def reindexState (e : M ≃ M') (s : State M B) : State M' B := s ∘ e.symm

def reindexOp (e : M ≃ M') (op : Op M B) : Op M' B :=
  reindexState e ∘ op ∘ reindexState e.symm

def reindexTest (e : M ≃ M') (p : Test M B) : Test M' B := p ∘ reindexState e.symm

def run (ops : List (Op M B)) (s : State M B) : State M B :=
  ops.foldl (fun state op => op state) s

inductive Cell (Reg Handle : Type) where
  | reg (r : Reg)
  | mem (handle : Handle) (offset : Nat)
  deriving DecidableEq

def Cell.handleRegion {Reg Handle : Type} (h : Handle) : Set (Cell Reg Handle) :=
  {c | ∃ offset, c = .mem h offset}

/-- A dynamic offset may depend on the state. Its target has the fixed handle. -/
def store {Reg Handle : Type} [DecidableEq Reg] [DecidableEq Handle]
    (h : Handle) (offset : State (Cell Reg Handle) B → Nat)
    (value : State (Cell Reg Handle) B → B) : Op (Cell Reg Handle) B :=
  fun s c => if c = .mem h (offset s) then value s else s c

end Silmaril.Semantics.Maurer
