module

public import Silmaril.SSA.WholeToken.Defs
import Silmaril.Proofs.SSA.WholeToken

/-!
# What owning an atomic location tells us about the view

Neel Krishnaswami, *ssa-v2*, concurrent `ra/cas.md` §§4.5 and 6.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.WholeToken
open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- For the empty protocol the first timestamp suffices, even at fraction one. -/
theorem snapshot_iff (l : A) (h : Hist A) (V : RA.View A) :
    Snapshot l h V ↔ h.Chain ∧ h.firstTs ≤ V.ts l :=
  Proofs.snapshot_iff l h V

/-- A compatible whole token can still admit a stale mismatch. This is a
snapshot of the world, without an execution producing this owner. -/
theorem stale (l : A) :
    let h := CASDiscard.history l (.num 0) (.num 1)
    let V := RA.View.pt l 1
    let m := (whole l h).1.1
    Snapshot l h V ∧ V.ts l < h.lastTs ∧ ¬ h.lastVw ≤ V ∧
      CASOutcomes.Step l (.num 1) (.num 1) V m (.inl (.num 0)) V m :=
  Proofs.stale l

/-- When one holding has the full token, seeing a given timestamp and
publication there is equivalent to seeing them at some holding with a share. -/
theorem visible_iff {Fam Fml ι : Type} [Nominal A Fam] [Nominal A Fml] [DecidableEq ι]
    {p : ι → APart A Fam Fml} {s : Finset ι} {z : APart A Fam Fml} {i : ι} {l : A}
    {Q : Fam} {start : ℕ} (parts : BigJoin p s z) (hi : i ∈ s)
    (full : (p i).1.2.val l = some (ACell.full Q start))
    (V : ι → RA.View A) (t : ℕ) (U : RA.View A) :
    (t ≤ (V i).ts l ∧ U ≤ V i) ↔
      ∃ j ∈ s, (p j).1.2.val l ≠ none ∧ t ≤ (V j).ts l ∧ U ≤ V j :=
  Proofs.visible_iff parts hi full V t U

/-- Seeing the first message suffices to unshare. On a chain, every
outcome reads the last value and acquires its publication. -/
theorem unshare {l : A} {h : Hist A} {V : RA.View A} {m : Mem A}
    (e : m.val l = some ⟨h⟩) (chain : h.Chain) (seen : h.firstTs ≤ V.ts l) :
    (∃ U n, (Atomic.mach A).ActStep ⟨.inr .unshare, (l, V)⟩ m ∅ (h.lastVal, U) n) ∧
    (∀ B b U n, (Atomic.mach A).ActStep ⟨.inr .unshare, (l, V)⟩ m B (b, U) n →
      b = h.lastVal ∧ h.lastTs < U.ts l ∧ h.lastVw ≤ U) :=
  Proofs.unshare e chain seen

/-- In CAS §4.5, every step-one configuration satisfying `RInv` has a
variant obtained by increasing only the main view.
It fails `Good.vD` at that set of names. -/
theorem unknown_view
    {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {B W X Fml : Type} [NomSepAlg A B] [NomSepAlg A W] [Nominal A X] [Nominal A Fml]
    {M : Machine A S W} {R : Over M B}
    {sem : Fml → Set (Part A W Fml)} {t : A} {g : Part A W Fml} {D : Finset A}
    {s : St A S X} {V : Views A} {m : B} {σ : Pool.Cfg A S W Fml X}
    (h : RInv R sem t g D (s, V) m σ) :
    ∃ U : Views A, V.main ≤ U.main ∧ V.thr = U.thr ∧ V.lk = U.lk ∧
      RInv R sem t g D (s, U) m σ ∧ ¬ supp U ⊆ D :=
  Proofs.unknown_view h

end SSA.WholeToken
