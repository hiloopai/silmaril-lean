module

public import Silmaril.SSA.RunEffects.DetLoop.Defs
public import Silmaril.SSA.Refinement.DeterministicPools.Thms
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Heap

/-! Independent finite disposal program for Neel Krishnaswami's designated
SC heap. The designated machine needs only ordinary free, never exhale. -/

public section

namespace SSA.RunEffects.DetLoop

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg

variable {A F Y : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A Y]
  {sem : F → Set (Part A (Heap A) F)} {D : Finset A} {p : Part A (Heap A) F}
  {l : A} {ls : List A} {w : Heap A}

/-- The tree needs only the names of the addresses to free. -/
theorem freeThenBot_supported (h : ls.toFinset ⊆ D) :
    Supports (↑D : Set A) (freeThenBot Y ls) :=
  Proofs.freeThenBot_supported h

/-- This tree cannot return, even when the list is invalid. -/
theorem freeThenBot_no_exit (ls : List A) (w : Heap A) (B : Finset A) (y : Y) (w' : Heap A) :
    ¬ (model A).Mt.Exits (freeThenBot Y ls) w B y w' :=
  Proofs.freeThenBot_no_exit ls w B y w'

/-- On a duplicate-free list of owned addresses the program diverges
without fault in every frame. -/
theorem freeThenBot_det (nd : ls.Nodup) (owned : ls.toFinset ⊆ w.dom) :
    (model A).Mt.Det (freeThenBot Y ls) {w} :=
  Proofs.freeThenBot_det nd owned

/-- Enumerating the entire owned domain empties just the base part by
autonomous steps. The order of the enumeration is immaterial. -/
theorem freeThenBot_releases (nd : ls.Nodup) (eq : ls.toFinset = p.1.dom) :
    Releases (model A).Mt sem D p (freeThenBot Y ls) :=
  Proofs.freeThenBot_releases nd eq

end SSA.RunEffects.DetLoop
