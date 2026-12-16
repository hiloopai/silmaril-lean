module

public import Silmaril.SSA.AssertionCompleteness.Targets.Defs
public import Silmaril.Semantics.Relational.UB.WP.Defs

/-!
# The point tests in Neel Krishnaswami's C4

New definitions for the nominal machine of *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-morphism-oracle.md`.
-/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness

open _root_.SSA Ref Nom
open Silmaril.Relational.UB

/-- Safety-sensitive weakest precondition of the complement of a point. -/
def excludes {X : Type*} (d : Option (Set X)) (x : X) : Prop :=
  Catastrophic.wp (· ≠ x) d

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l k : S.LTy}

/-- The ghost ranges over whole outcomes, including possible divergence.
Private names are quotiented by nominal restriction. -/
abbrev Outcome (I : Model N S W) (l : S.LTy) := Option (Res N (I.lab l × W))

/-- Whole inputs admitted by a footprint. The frame may be arbitrary. -/
def extensions {W : Type*} [SepAlg W] (U : Set W) : Set W :=
  {w | ∃ h ∈ U, ∃ g, SepAlg.Join h g w}

/-- Oracle formula on environment, whole input state and forbidden outcome.
An entailment between such formulae is inclusion of their denotations. -/
def query (P : Assn I Γ) (r : RTm I Γ l .reg) : Set (I.env Γ × W × Outcome I l) :=
  {p | p.2.1 ∈ extensions (P.sat p.1) ∧ excludes (I.M.out (r.den p.1) p.2.1) p.2.2}

/-- A label query also binds the entry and its argument. -/
def labQuery (M : LTyR I Γ k) (t : RTm I Γ l (.lab k)) :
    Set (I.env Γ × I.lab k × W × Outcome I l) :=
  {p | p.2.2.1 ∈ extensions (M.at p.1 p.2.1) ∧
    excludes (I.M.out (t.den p.1 p.2.1) p.2.2.1) p.2.2.2}

/-- Original partial typing at the stated exits, with an arbitrary grade. -/
def Typed (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)
    (r : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∃ ε, Der sg e (.reg .part L r P ε)

/-- One final use of (Ext) as in the ideas note §6.8, with both typing
premises checked in the pinned calculus and two valid entailments. -/
structure ExtReg (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)
    (r s : RTm I Γ l .reg) (P : Assn I Γ) : Prop where
  left : Typed sg e L r P
  right : Typed sg e L s P
  forward : query P r ⊆ query P s
  backward : query P s ⊆ query P r

/-- Label analogue. The endpoint typings omit the effect of each entry,
exactly as in the port's `EqLab`. -/
structure ExtLab (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)
    (s t : RTm I Γ l (.lab k)) (M : LTyR I Γ k) : Prop where
  left : Der sg e (.lab .part L s (M.set .none))
  right : Der sg e (.lab .part L t (M.set .none))
  forward : labQuery M s ⊆ labQuery M t
  backward : labQuery M t ⊆ labQuery M s

end Silmaril.SSA.MorphismCompleteness
