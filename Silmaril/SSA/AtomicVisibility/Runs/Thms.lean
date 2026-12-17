module

public import Silmaril.SSA.AtomicVisibility.Defs
public import Silmaril.SSA.WholeToken.Thms
import Silmaril.Proofs.SSA.AtomicVisibility.Visible

/-!
# Prior visibility for a whole token in Neel Krishnaswami's atomic RA pool

New proofs of (RA-V) for initialized runs, *ssa-v2*, concurrent
`ra/cas.md` §6 and `hiding.md` §3 (R2). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.AtomicVisibility

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

/-- Share transport alone preserves the distributed publication invariant. -/
theorem transport {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    [Nominal A X] {σ σ' : St A S X} {vs vs' : Views A}
    {d d' : WData A S (CMem A Fam) Fml X} {r r' : Reserve A Fam Fml}
    (h : Covered σ vs d r) (move : Transport σ vs d r σ' vs' d' r') :
    Covered σ' vs' d' r' :=
  Proofs.transport h move

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {D B : Finset A} {g z : APart A Fam Fml} {V : RA.View A} {m' : Mem A}
  {w w' : World A Fam Fml X} {cfg' : St A (Atomic.asig A) X × Views A}

/-- Initialize from local safety beside an idle frame. No view premise
about atomic messages is needed if there are no live atomic cells. -/
theorem init (qf lf : A → Fml) {c : Tree (thrSigF A Fml (Atomic.asig A)).R X}
    {p : APart A Fam Fml} (safe : Protocols.ASafe semR app Qm Spm D V c p)
    (join : Join p g z) (cells : z.1.2 = FMap.empty) (handles : z.2.1 = FMap.empty)
    (locks : z.2.2.1 = FMap.empty) (names : supp (𝔸 := A) z ⊆ D) :
    Fits semR app Qm Spm g (initial qf lf D V c p z) :=
  Proofs.init qf lf safe join cells handles locks names

/-- With no atomic cells the reserve contains no location. -/
theorem empty (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty) :
    Covered w.cfg.1 w.cfg.2 w.data w.reserve :=
  Proofs.empty fit cells

/-- Every step fresh for the known names admits a compatible successor,
for the given decomposition and the exact resulting pool and memory. -/
theorem step (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (hs : RPoolStep (Atomic.mach A) w.cfg w.mem B cfg' m')
    (fresh : Disjoint B w.known) :
    ∃ u, Edge semR app Qm Spm g w B u ∧ u.cfg = cfg' ∧ u.mem = m' :=
  Proofs.step hQ hSp fit hs fresh

/-- Along every compatible chain, the world fits, the names grow, and
each live message retains a positive share at a sufficient view. -/
theorem chain (run : Machine.Chain (Edge semR app Qm Spm g) w B w')
    (fit : Fits semR app Qm Spm g w) (cov : Covered w.cfg.1 w.cfg.2 w.data w.reserve) :
    Fits semR app Qm Spm g w' ∧ w.known ⊆ w'.known ∧
      Covered w'.cfg.1 w'.cfg.2 w'.data w'.reserve :=
  Proofs.chain run fit cov

/-- Every finite raw run admits a compatible chain from the given world.
Freshen steps as necessary. The endpoint is a finite permutation of the
given pool (including all views) and memory. -/
theorem reaches (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (run : RPoolReaches (Atomic.mach A) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : World A Fam Fml X),
      Machine.Chain (Edge semR app Qm Spm g) w B u ∧ u.cfg = π • cfg' ∧ u.mem = π • m' :=
  Proofs.reaches hQ hSp fit run

/-- For a terminating run the renamed chain even preserves the original
outcome modulo the pool's fresh-name binder. -/
theorem exits (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) {x : X}
    (run : RPoolExitsV (Atomic.mach A) w.cfg w.mem B x V m') :
    ∃ B' y u, Machine.Chain (Edge semR app Qm Spm g) w B' u ∧ u.cfg.1.Done y ∧
      (y, u.cfg.2.view Thr.main, u.data.pt Thr.main) ∈ Qm u.known ∧
      Res.mk B (x, V, m') = Res.mk B' (y, u.cfg.2.view Thr.main, u.mem) :=
  Proofs.exits hQ hSp fit run

/-- Erase the annotation of a completed chain, keeping even the bound names. -/
theorem to_exits {x : X} (run : Machine.Chain (Edge semR app Qm Spm g) w B w')
    (done : w'.cfg.1.Done x) :
    RPoolExitsV (Atomic.mach A) w.cfg w.mem B x (w'.cfg.2.view Thr.main) w'.mem :=
  Proofs.to_exits run done

variable {l : A} {i : Thr A} {Q : Fam} {t₀ : ℕ}

/-- Read the full cell from a framed occurrence of the logical token. -/
theorem full_of_token {p q : APart A Fam Fml} (tok : q ∈ atTok Fml 1 l Q V) (sub : Sub q p) :
    ∃ t, p.1.2.val l = some (ACell.full Q t) :=
  Proofs.full_of_token tok sub

omit [DecidableEq A] [Infinite A] in
/-- Recover visibility at the physical names after freshening a path. -/
theorem visible_of_rename (π : FinPerm A) {m : Mem A} {l : A} {V : RA.View A} {hist : Hist A}
    (e : (π • m).val (π l) = some ⟨hist⟩) (vis : Visible (π l) hist (π • V)) :
    ∃ h, m.val l = some ⟨h⟩ ∧ Visible l h V :=
  Proofs.visible_of_rename π e vis

/-- Whole-token visibility uses only the world's product, atomic reserve and
publication witnesses. In particular this works with ghost kinds and stronger
local clauses for atomic operations. -/
theorem visible_of_parts {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {σ : St A S X} {vs : Views A} {d : WData A S (CMem A Fam) Fml X} {r : Reserve A Fam Fml}
    (prod : BigJoin (d.part g) (wslots σ) z) (valid : r.Valid semR app d.x z.1)
    (cov : Covered σ vs d r) (hi : i ∈ σ.threads)
    (full : (d.pt i).1.2.val l = some (ACell.full Q t₀)) :
    ∃ h, z.1.1.val l = some ⟨h⟩ ∧ h.firstTs = t₀ ∧ h.Chain ∧ Visible l h (vs.view i) :=
  Proofs.visible_of_parts prod valid cov hi full

/-- A whole-cell thread already sees every timestamp and every coordinate
of every publication in the physical history. -/
theorem full_visible (fit : Fits semR app Qm Spm g w)
    (cov : Covered w.cfg.1 w.cfg.2 w.data w.reserve) (hi : i ∈ w.cfg.1.threads)
    (full : (w.data.pt i).1.2.val l = some (ACell.full Q t₀)) :
    ∃ h, w.mem.val l = some ⟨h⟩ ∧ h.firstTs = t₀ ∧ h.Chain ∧ Visible l h (w.cfg.2.view i) :=
  Proofs.full_visible fit cov hi full

/-- (RA-V) for any live thread after any number of compatible steps from
a world without atomic cells. No final visibility premise. -/
theorem reachable_visible (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (run : Machine.Chain (Edge semR app Qm Spm g) w B w') (hi : i ∈ w'.cfg.1.threads)
    (full : (w'.data.pt i).1.2.val l = some (ACell.full Q t₀)) :
    ∃ h, w'.mem.val l = some ⟨h⟩ ∧ h.firstTs = t₀ ∧ h.Chain ∧ Visible l h (w'.cfg.2.view i) :=
  Proofs.reachable_visible fit cells run hi full

/-- Every reachable physical state admits a good ownership assignment,
up to fresh names, in which *all* whole-token threads have prior visibility. -/
theorem reaches_visible (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (run : RPoolReaches (Atomic.mach A) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : World A Fam Fml X),
      u.cfg = π • cfg' ∧ u.mem = π • m' ∧ Machine.Chain (Edge semR app Qm Spm g) w B u ∧
      Fits semR app Qm Spm g u ∧
      ∀ i ∈ u.cfg.1.threads, ∀ l Q t, (u.data.pt i).1.2.val l = some (ACell.full Q t) →
        ∃ h, u.mem.val l = some ⟨h⟩ ∧ h.firstTs = t ∧ h.Chain ∧ Visible l h (u.cfg.2.view i) := by
  obtain ⟨π, B, u, path, ec, em⟩ := reaches hQ hSp fit run
  obtain ⟨fu, _, cov⟩ := chain path fit (empty fit cells)
  exact ⟨π, B, u, ec, em, path, fu, fun _ hi _ _ _ full => full_visible fu cov hi full⟩

/-- The failing CAS branch at a reached whole token is exactly a mismatch
against the last value, with no change to memory or view. -/
theorem mismatch_iff (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (run : Machine.Chain (Edge semR app Qm Spm g) w B w') (hi : i ∈ w'.cfg.1.threads)
    (full : (w'.data.pt i).1.2.val l = some (ACell.full Q t₀))
    {h : Hist A} (mem : w'.mem.val l = some ⟨h⟩) {a b x : Val A} :
    CASOutcomes.Step l a b (w'.cfg.2.view i) w'.mem (.inl x) V m' ↔
      h.lastVal ≠ a ∧ x = h.lastVal ∧ V = w'.cfg.2.view i ∧ m' = w'.mem :=
  Proofs.mismatch_iff fit cells run hi full mem

/-- If the postcondition gives the caller the whole token of its result,
visibility holds for the actual returned location, view and memory, without
any renaming or fresh-step premise on the caller. -/
theorem exits_visible {u : World A Fam Fml A} {P : RPostQ A (CMem A Fam) Fml A}
    (hQ : ∀ s t, s ⊆ t → P s ⊆ P t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app P Spm g u) (cells : u.whole.1.2 = FMap.empty)
    (returns : ∀ D y U p, (y, U, p) ∈ P D → ∃ Q t, p.1.2.val y = some (ACell.full Q t))
    (run : RPoolExitsV (Atomic.mach A) u.cfg u.mem B l V m') :
    ∃ h, m'.val l = some ⟨h⟩ ∧ Visible l h V :=
  Proofs.exits_visible hQ hSp fit cells returns run

omit [DecidableEq A] [Infinite A] in
/-- In particular no acquire is needed to dominate the last publication. -/
theorem Visible.last {h : Hist A} (vis : Visible l h V) :
    h.lastTs ≤ V.ts l ∧ h.lastVw ≤ V :=
  vis _ _ (h.reads_last 0).1

end SSA.AtomicVisibility
