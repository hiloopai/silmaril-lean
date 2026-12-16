module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldAt.Thms

/-!
# Ownership and publication in Neel Krishnaswami's atomic RA pool

New ghost bookkeeping for (RA-V), *ssa-v2*, concurrent `ra/cas.md` §6.
A deposit can own fractions of other locations. Its view is the publication
on the **enclosing** location. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.AtomicVisibility

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

/-- Keep the two witnesses of the world's `AtInv` explicit across steps. -/
structure Reserve (A Fam Fml : Type) [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml] where
  locs : Finset A
  part : A → APart A Fam Fml

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

/-- The body of `AtInv` at a particular decomposition of the extension. -/
def Reserve.Valid (r : Reserve A Fam Fml) (semR : RSem A (CMem A Fam) Fml)
    (app : Fam → Val A → Fml) (x : APart A Fam Fml) (zm : CMem A Fam) : Prop :=
  BigJoin r.part r.locs x ∧
    (∀ l ∈ r.locs, ∃ Q h ρ,
      AtOk semR app l Q h ρ (r.part l) ∧ zm.2.val l = some (ACell.full Q h.firstTs)) ∧
    ∀ l ∉ r.locs, zm.2.val l = none

/-- The live atomic history inside the part for this location. -/
def Reserve.Has (r : Reserve A Fam Fml) (l : A) (h : Hist A) : Prop :=
  l ∈ r.locs ∧ (r.part l).1.1.val l = some ⟨h⟩

/-- A share at a view at least as large as `U`. Every cell has positive fraction. -/
def Bears (p : APart A Fam Fml) (V : RA.View A) (l : A) (U : RA.View A) : Prop :=
  p.1.2.val l ≠ none ∧ U ≤ V

/-- A deposited share. The history component itself carries no cells. -/
def Reserve.Bears (r : Reserve A Fam Fml) (l : A) (U : RA.View A) : Prop :=
  ∃ k h, r.Has k h ∧ AtomicVisibility.Bears (r.part k) h.lastVw l U

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

/-- A share in a thread or in a scheduler lock. -/
def PoolBears (σ : St A S X) (vs : Views A) (d : WData A S (CMem A Fam) Fml X)
    (l : A) (U : RA.View A) : Prop :=
  (∃ i ∈ σ.threads, Bears (d.pt i) (vs.view i) l U) ∨
  (∃ k ∈ σ.lk.dom, Bears (d.lp k) (vs.lock k) l U)

/-- For each live entry, a share still carries the publication, including its
timestamp. Different entries may have different witnesses. -/
def Covered (σ : St A S X) (vs : Views A) (d : WData A S (CMem A Fam) Fml X)
    (r : Reserve A Fam Fml) : Prop :=
  ∀ l h, r.Has l h → ∀ t e, h.msg t = some e →
    t ≤ e.2.ts l ∧ (PoolBears σ vs d l e.2 ∨ r.Bears l e.2)

/-- The joins for an atomic change to the reserve. In an update, the writer
may give its *entire* share to the new deposit. -/
inductive Change (r : Reserve A Fam Fml) (p : APart A Fam Fml) (V : RA.View A) :
    Reserve A Fam Fml → APart A Fam Fml → RA.View A → Prop where
  | alloc {l Q t} {ht : 0 < t} {v ρ rest p' fl}
      (fresh : l ∉ r.locs) (split : Join ρ rest p)
      (token : Join rest (acell Fml l (ACell.full Q t)) p')
      (deposit : Join (hpt Fam Fml l (Hist.one t ht (v, V.set l t))) ρ fl) :
      Change r p V ⟨insert l r.locs, Function.update r.part l fl⟩ p' (V.set l t)
  | update {l h v ρ total ρ' p' fl}
      (live : l ∈ r.locs) (share : p.1.2.val l ≠ none)
      (old : Join (hpt Fam Fml l h) ρ (r.part l))
      (take : Join p ρ total) (give : Join ρ' p' total)
      (deposit : Join (hpt Fam Fml l (h.add (h.lastTs + 1) (Nat.succ_pos _)
        (v, casVw l V h.last h.lastTs))) ρ' fl) :
      Change r p V ⟨r.locs, Function.update r.part l fl⟩ p' (casVw l V h.last h.lastTs)
  | retire {l h ρ rest Q t total p' U h'}
      (live : l ∈ r.locs) (old : Join (hpt Fam Fml l h) ρ (r.part l))
      (token : Join rest (acell Fml l (ACell.full Q t)) p)
      (take : Join rest ρ total) (privateHistory : Join total (hpt Fam Fml l h') p')
      (acquire : h.lastVw ≤ U) :
      Change r p V ⟨r.locs.erase l, r.part⟩ p' U

/-- The part of a world transition relevant to visibility. Reserve-preserving
steps transport shares to equal or larger views. Atomic changes specify the
actual product joins and leave the other threads and locks alone. -/
inductive Transport (σ : St A S X) (vs : Views A)
    (d : WData A S (CMem A Fam) Fml X) (r : Reserve A Fam Fml) :
    St A S X → Views A → WData A S (CMem A Fam) Fml X → Reserve A Fam Fml → Prop where
  | keep {σ' vs' d'}
      (move : ∀ l U, PoolBears σ vs d l U → PoolBears σ' vs' d' l U) :
      Transport σ vs d r σ' vs' d' r
  | act {i c p' V' x' r'} (hi : i ∈ σ.threads) (grow : vs.view i ≤ V')
      (change : Change r (d.pt i) (vs.view i) r' p' V') :
      Transport σ vs d r (σ.setTree i (Tree.forget c)) (vs.setView i V')
        ((d.setThr i c p').setX x') r'

/-- A state of the original pool with the witnesses used by its world proof. -/
structure World (A Fam Fml X : Type) [DecidableEq A] [Infinite A] [Nominal A Fam]
    [Nominal A Fml] [Nominal A X] where
  cfg : St A (Atomic.asig A) X × Views A
  mem : Mem A
  known : Finset A
  data : WData A (Atomic.asig A) (CMem A Fam) Fml X
  whole : APart A Fam Fml
  reserve : Reserve A Fam Fml

/-- Initial annotation, with no live atomic locations. -/
noncomputable def initial (qf lf : A → Fml) (D : Finset A) (V : RA.View A)
    (c : Tree (thrSigF A Fml (Atomic.asig A)).R X) (p z : APart A Fam Fml) : World A Fam Fml X :=
  ⟨(St.init (Tree.forget c), Views.init V), z.1.1, D,
    ⟨fun _ => c, fun _ => p, qf, lf, fun _ => emp, emp⟩, z, ⟨∅, fun _ => emp⟩⟩

variable (semR : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
  (Qm : RPostQ A (CMem A Fam) Fml X) (Spm : RPostS A (CMem A Fam) Fml)
  (g : APart A Fam Fml)

/-- The original good world, with an explicit decomposition witnessing its invariant. -/
def Fits (w : World A Fam Fml X) : Prop :=
  Protocols.AGood semR app Qm Spm g w.known w.cfg.1 w.cfg.2 w.mem w.data w.whole ∧
    w.reserve.Valid semR app w.data.x w.whole.1

/-- An actual fresh pool step together with compatible ownership choices.
Visibility is a consequence of chaining these steps from initialization. -/
def Edge (w : World A Fam Fml X) (B : Finset A) (w' : World A Fam Fml X) : Prop :=
  RPoolStep (Atomic.mach A) w.cfg w.mem B w'.cfg w'.mem ∧ Disjoint B w.known ∧
    w.known ⊆ w'.known ∧ Fits semR app Qm Spm g w' ∧
    Transport w.cfg.1 w.cfg.2 w.data w.reserve w'.cfg.1 w'.cfg.2 w'.data w'.reserve

/-- Prior visibility of the entire live history, before any further acquire. -/
def Visible (l : A) (h : Hist A) (V : RA.View A) : Prop :=
  ∀ t e, h.msg t = some e → t ≤ V.ts l ∧ e.2 ≤ V

end SSA.AtomicVisibility
