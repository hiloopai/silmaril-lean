module

public import Silmaril.SSA.AtomicVisibility.Defs

/-!
# Accounting for resources in Neel Krishnaswami's atomic RA pool

New bookkeeping for *ssa-v2*, concurrent `ra/cas.md` §7.1.
The assertion deposited at a free lock can contain **any** part of the
product algebra. Count its components separately, including the right to
hold a scheduler lock. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.AtomicVisibility.Accounting

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

/-- Additive quantities at one name. For fractional cells count the total
and also the fraction with metadata different from a given label. -/
inductive Axis (Fam Fml : Type) where
  | heap | handle | run
  | atomic | otherAtomic (Q : Fam) (t : ℕ)
  | lock | otherLock (P : Fml) | held

/-- An ownership assignment for a pool over a signature. The common
resource proof does not depend on the particular thread trees. -/
structure Assignment (A Fam Fml X : Type) (S : ActSig.{0}) [DecidableEq A] [Infinite A]
    [Nominal A Fam] [Nominal A Fml] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] where
  cfg : St A S X × Views A
  mem : Mem A
  known : Finset A
  data : WData A S (CMem A Fam) Fml X
  whole : APart A Fam Fml
  reserve : Reserve A Fam Fml

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

/-- The amount in one part. An absent cell always contributes zero. -/
noncomputable def mass (a : A) (u : Axis Fam Fml) (p : APart A Fam Fml) : ℚ := by
  classical
  exact match u with
  | .heap => if a ∈ p.1.1.dom then 1 else 0
  | .handle => if a ∈ p.2.1.dom then 1 else 0
  | .run => if a ∈ p.2.2.2.dom then 1 else 0
  | .atomic => (p.1.2.val a).elim 0 ACell.q
  | .otherAtomic Q t => (p.1.2.val a).elim 0 fun c => if c.fam = Q ∧ c.t0 = t then 0 else c.q
  | .lock => (p.2.2.1.val a).elim 0 LCell.q
  | .otherLock P => (p.2.2.1.val a).elim 0 fun c => if c.fml = P then 0 else c.q
  | .held => (p.2.2.1.val a).elim 0 fun c => if c.held then 1 else 0

/-- When a scheduler lock is free its publication holds the right to
acquire. On acquisition that unit becomes a held flag on a fractional cell. -/
noncomputable def right (a : A) (u : Axis Fam Fml) (k : A) : ℚ := by
  classical
  exact if a = k ∧ u = .held then 1 else 0

/-- Include equality because a CAS may read a message at the current timestamp. -/
def below (l : A) (t : ℕ) (V : RA.View A) (x : ℚ) : ℚ :=
  if V.ts l ≤ t then x else 0

/-- Deposit view for a live atomic location. The default is unused in a good world. -/
noncomputable def publication (r : Reserve A Fam Fml) (k : A) : RA.View A :=
  ((r.part k).1.1.val k).elim RA.View.zero fun e => e.val.lastVw

/-- Exclude the location being tested. Its own deposit cannot return to
circulation during this lifetime without advancing its timestamp. -/
noncomputable def stored (a : A) (u : Axis Fam Fml) (l : A) (t : ℕ)
    (r : Reserve A Fam Fml) : ℚ :=
  ∑ k ∈ r.locs.erase l, below l t (publication r k) (mass a u (r.part k))

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

/-- Resources in threads and scheduler locks at or below a cut in the view. -/
noncomputable def circulating (a : A) (u : Axis Fam Fml) (l : A) (t : ℕ)
    (σ : St A S X) (vs : Views A) (d : WData A S (CMem A Fam) Fml X) : ℚ := by
  classical
  exact (∑ i ∈ σ.threads, below l t (vs.view i) (mass a u (d.pt i))) +
    ∑ k ∈ σ.lk.dom, below l t (vs.lock k)
      (mass a u (d.lp k) + if σ.lk.val k = some .free then right a u k else 0)

/-- A live atomic cell at a previously known name keeps its protocol and
initial timestamp. Removal is allowed. Creation needs a fresh name. -/
def Retained (D : Finset A) (old new : FMap A (ACell Fam)) : Prop :=
  ∀ a ∈ D, new.val a ≠ none → new.val a = old.val a

/-- Supplement to share transport. For ordinary steps no amount at an
old name can move to a lower view. Atomic changes use the original joins. -/
inductive Flow (D : Finset A) (σ : St A S X) (vs : Views A)
    (d : WData A S (CMem A Fam) Fml X) (r : Reserve A Fam Fml) :
    St A S X → Views A → WData A S (CMem A Fam) Fml X → Reserve A Fam Fml → Prop where
  | keep {σ' vs' d'} (move : ∀ a ∈ D, ∀ u l t,
      circulating a u l t σ' vs' d' ≤ circulating a u l t σ vs d) :
      Flow D σ vs d r σ' vs' d' r
  | act {i c p' V' x' r'} (hi : i ∈ σ.threads) (grow : vs.view i ≤ V')
      (change : Change r (d.pt i) (vs.view i) r' p' V') :
      Flow D σ vs d r (σ.setTree i (Tree.forget c)) (vs.setView i V')
        ((d.setThr i c p').setX x') r'

/-- A fresh pool transition with both kinds of ownership bookkeeping
on the **same** successor. The step theorem constructs these witnesses. -/
def Linked (semR : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
    (Qm : RPostQ A (CMem A Fam) Fml X) (Spm : RPostS A (CMem A Fam) Fml)
    (g : APart A Fam Fml) (w : World A Fam Fml X) (B : Finset A) (w' : World A Fam Fml X) : Prop :=
  Edge semR app Qm Spm g w B w' ∧ Retained w.known w.whole.1.2 w'.whole.1.2 ∧
    Flow w.known w.cfg.1 w.cfg.2 w.data w.reserve w'.cfg.1 w'.cfg.2 w'.data w'.reserve

end SSA.AtomicVisibility.Accounting
