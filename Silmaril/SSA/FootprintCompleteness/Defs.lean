module

public import Silmaril.SSA.VectorTypicality.Thms

/-!
# Footprints for Neel Krishnaswami's C2

New definitions for *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA` for the source revision and attribution.
-/

@[expose] public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Every core can occur inside some input, at the same environment.
The core need not by itself satisfy the precondition. -/
def Tested (C P : Assn (model N) Γ) : Prop :=
  ∀ γ h, h ∈ C.sat γ → ∃ g w, Join h g w ∧ w ∈ P.sat γ

/-- The inputs with at most `k` owned cells. -/
def small (k : ℕ) (P : Assn (model N) Γ) : Assn (model N) Γ where
  sat γ := {h | h ∈ P.sat γ ∧ h.dom.card ≤ k}
  smul_mem π γ h hh := ⟨P.smul_mem π γ h hh.1, by simpa using hh.2⟩

/-- Each admissible input contains an admissible subheap of bounded size.
The total size of the input and the number of possible subheaps are unrestricted. -/
def Based (k : ℕ) (P : Assn (model N) Γ) : Prop :=
  P.Entails ((small k P).star .top)

/-- A minimal admissible heap has no proper admissible subheap at the same parameters. -/
def MinimalInput (P : Assn (model N) Γ) (γ : (model N).env Γ) (w : Heap N) : Prop :=
  w ∈ P.sat γ ∧ ∀ h g, Join h g w → h ∈ P.sat γ → h = w

/-- Closure under disjoint heap extension at fixed parameters. -/
def Upward (U : Assn (model N) Γ) : Prop := (U.star .top).Entails U

end SSA.FootprintCompleteness
