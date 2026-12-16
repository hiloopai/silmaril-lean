module

public import Silmaril.SSA.Krishnaswami.Model.RARefine.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
public import Silmaril.SSA.SeparationComparison.Standard.Thms
import Silmaril.Proofs.SSA.SeparationComparison.Slots
import Silmaril.Proofs.SSA.SeparationComparison.Shared

/-! Two-slot parallel refinement and its shared-invariant limit.
New Silmaril proofs for Neel Krishnaswami's *ssa-v2* §9.5.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine RA

variable {A W X Y : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {D : Finset A} {w : W}
  {c c' : Tree S.R X} {t t' : Tree S.R Y}

variable {V : Type} [Nominal A V] {c₁ c₂ : Tree (raSig A V).R X} {t₁ t₂ : Tree (raSig A V).R Y}
  {h k u r z : WStore A V}

/-- Exchange both slots in a one-way comparison of pool observations. -/
theorem swap_inclusion
    (he : ∀ o, M.PExitsTo D c t w o → M.PExitsTo D c' t' w o)
    (hd : M.PDiv D c t w → M.PDiv D c' t' w) :
    (∀ o, M.PExitsTo D t c w o → M.PExitsTo D t' c' w o) ∧
      (M.PDiv D t c w → M.PDiv D t' c' w) :=
  Proofs.swap_inclusion he hd

/-- Slot reversal preserves refinement even when a reachable fault masks exits. -/
theorem swap_inter (s : M.Sched) (e : M.Equivariant) (i : M.NoInvent)
    (g : Known D c t w) (g' : Known D c' t' w)
    (hh : M.RefAt (s.inter c t) (s.inter c' t') w) :
    M.RefAt (s.inter t c) (s.inter t' c') w :=
  Proofs.swap_inter s e i g g' hh

/-- Simultaneous replacement needs safety only of the two specifications on their own parts. -/
theorem raW_inter_both
    (l : (raW A V).Refines c₁ c₂ {h}) (b : (raW A V).Refines t₁ t₂ {k})
    (hc : ¬ (raW A V).Faults c₂ h) (ht : ¬ (raW A V).Faults t₂ k)
    (hu : Join k u r) (hw : Join h r z)
    (g : Known D c₁ t₁ z) (g' : Known D c₂ t₂ z) :
    (raW A V).RefAt (raWSched.inter c₁ t₁) (raWSched.inter c₂ t₂) z :=
  Proofs.raW_inter_both l b hc ht hu hw g g'

open SSA.Std

/-- Equality of every outcome need not preserve safety with a shared invariant. -/
theorem shared_overwrite (l : A) :
    let M := (model A).Mt
    let I : Set (Heap A) := {Heap.single l (.num 0), Heap.single l (.num 2)}
    let c := writeT l (.num 2)
    let d := (writeT l (.num 1)).bind fun _ => c
    (∀ w, M.out d w = M.out c w) ∧
      M.Safe I {l} c emp (fun _ => {p | p.2 = emp}) ∧
      ¬ M.Safe I {l} d emp (fun _ => Set.univ) :=
  Proofs.shared_overwrite l

end SSA.SeparationComparison
