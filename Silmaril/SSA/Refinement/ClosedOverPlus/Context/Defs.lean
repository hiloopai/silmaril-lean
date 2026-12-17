module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Defs

/-! Neel Krishnaswami's programs with holes, testing erased RA outcomes including deadlock. -/

@[expose] public section

namespace SSA.Refinement.ClosedOverPlus

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

variable {F : Type} [Nominal A F] {H : ActSig.{0}}
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]

/-- Use exactly the tests of `Over.CtxEq`. Both fillings must have the hole types.
The name bounds and the frame concern SC memory. The current view is local to h. -/
def CtxCompare (R : Over M Mem) (rel : ∀ {α : Type}, Option (Set α) → Option (Set α) → Prop)
    (sem : F → Set (Part A W F)) (ty : HoleTy A W F H)
    (s : Finset A) (r r' : Fill A S F H) : Prop :=
  Fill.HasRev M sem ty s r ∧ Fill.HasRev M sem ty s r' ∧
    ∀ (X : Type) [Nominal A X] (Φ : Fill A S F H → Tree (thrSigF A F S).R X)
      (Q : Finset A → Set (X × Part A W F)) (D : Finset A) (h g : W) (V : RA.View A) (m : Mem),
      HoledRev M sem ty Φ Q (fun _ => ∅) D (h, emp) → s ⊆ D → supp h ⊆ D → supp g ⊆ D →
      Join h g (R.erase m) → R.CurAt V h m →
      rel (closed R (Φ r) V m) (closed R (Φ r') V m)

/-- Inclusion of nonfaulting, erased RA observations in every admissible test. -/
abbrev CtxLe (R : Over M Mem) := CtxCompare (F := F) (H := H) R (@OutLe)

/-- Equality of erased RA observations including possible deadlock in every admissible test. -/
abbrev CtxEq (R : Over M Mem) := CtxCompare (F := F) (H := H) R (fun a b => a = b)

end SSA.Refinement.ClosedOverPlus
