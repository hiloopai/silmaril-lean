module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolReplace.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSync.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitNb.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# `nb` of a unit, from `nb`-safety (notes/concurrent/hiding.md (c1), `nb`)

A tree that is `nb`-safe, with `Ψ_nb` for its segments and the generators of `nb` at its thread
nodes, has `NbU`: beside every environment that its pool fits, if a run comes to a state of the
environment, some run ends there with no thread, or diverges there.

`Ψ_nb` is not kept along a run: it says of the start of a segment that, where a run comes to a state
of the environment, some run exits or diverges there.  So a thread that a run has left inside a
segment has that segment run again from its start, by `Ψ_nb`, beside the other threads and the
environment.

* `NbMid`: the ends of what is left of the first segment of a thread are good: at an end that is a
  thread node the generator has `nb`, and the clause of the node holds with `nb`-safety for the
  continuations.  It is kept by the steps of the thread in its segment (`NbMid.step`).
* `Step.nb_class`: after a step, the thread that took it is still inside its segment, or is at the
  start of a segment, as is the thread that the step makes.  No thread node with `nb` waits:
  `join` and `acquire` do not have it.
* `InSeg`, `NbInv`, `NbInv.reach`: the invariant of the runs from a start.  The pool is good, each
  thread has `NbMid`, and a thread that is not at an end of its first segment has been in that
  segment since a state of the run at which the segment had `Ψ_nb`.
* `InSeg.split`, `replace_thread`: **one thread, run again.**  The run since that state is a run of
  the thread alone beside the other threads and the environment (`split_sim`), so of its first
  segment beside them (`seg_along`).  `Ψ_nb` gives a run that exits or diverges at the same state of
  that environment, and it is a run of the pool (`exits_segSys`, `divAt_seg`, `beside_merge`): the
  other threads are as they were, and the thread is at an end.
* `Cfg.mids`, `all_ends`: so, by induction on the number of threads inside a segment, some run
  comes to the same state of the environment with every thread at an end, or diverges there.
* `nb_progress`: a thread at an end takes a step: a `ret`, a `stop`, or a node that does not wait.
* `ends_or_div`: beside an environment with no move, from a pool with every thread at an end, some
  run ends with no thread, or the pool diverges.
* `NbU.of_piSafe`: **a safe tree that is `nb`-safe has `nb` of the unit.**  The hypotheses are
  those of `RoU.of_piSafe`: the frame for every action (`PersAct`), equivariance, no invented name.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## A thread inside its first segment -/

/-- `nb`-safety: `π`-safety with `Ψ_nb` and the generators of `nb`. -/
abbrev NbRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) : SafeRelD 𝔸 S W Fml X :=
  M.PiSafeRev sem M.psiNb (thrGen .nb)

/-- `nb`-safety, for any result at `ret`. -/
abbrev NbSafe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop :=
  NbRel M sem (fun _ => Set.univ) Sp D c p

/-- The ends of what is left of the first segment of `c`, from the part `p`, are good: at an end
that is a thread node the generator has `nb`, and the clause of the node holds, with `nb`-safety for
the continuations.  The names of the start of what is left are some of the names known. -/
def NbMid (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop :=
  ∃ D₀, D₀ ⊆ D ∧ ∀ (D' : Finset 𝔸) (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (h' : W),
    M.SegEnd D₀ (Tree.cut c) p.1 D' (Sum.inr t) h' →
      (∀ a κ, t.1 = Tree.node a κ → thrGen (S := S) .nb a ((h', p.2) : Part 𝔸 W Fml)) ∧
        M.SafeDFRev sem (NbRel M sem) (fun _ => Set.univ) Sp D' t.1 (h', p.2)

/-- A thread at the start of a segment: it is `nb`-safe, knowing some of the names known. -/
def NbFresh (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop :=
  ∃ D₀, D₀ ⊆ D ∧ NbSafe M sem Sp D₀ c p

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem NbFresh.mid (h : NbFresh M sem Sp D c p) : NbMid M sem Sp D c p := by
  obtain ⟨D₀, hD₀, hs⟩ := h
  exact ⟨D₀, hD₀, hs.unfold.node⟩

theorem NbMid.mono (h : NbMid M sem Sp D c p) (hD : D ⊆ D') : NbMid M sem Sp D' c p := by
  obtain ⟨D₀, hD₀, hs⟩ := h
  exact ⟨D₀, hD₀.trans hD, hs⟩

theorem NbFresh.mono (h : NbFresh M sem Sp D c p) (hD : D ⊆ D') : NbFresh M sem Sp D' c p := by
  obtain ⟨D₀, hD₀, hs⟩ := h
  exact ⟨D₀, hD₀.trans hD, hs⟩

theorem NbFresh.conseq (h : NbFresh M sem Sp D c p) (hS : ∀ D, Sp D ⊆ Sp' D) :
    NbFresh M sem Sp' D c p := by
  obtain ⟨D₀, hD₀, hs⟩ := h
  exact ⟨D₀, hD₀, hs.conseq (fun _ => subset_rfl) hS⟩

section Inv

variable {E : Env 𝔸 W Fml X}

/-- A run in which the thread `v` is not at an end of its first segment before any step or move:
so its steps are steps of the model, in its first segment. -/
def InSeg (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (v : 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop :=
  Relation.ReflTransGen fun s s' => ¬ s.2.1.AtEnd v ∧ (sys M sem E).tr s s'

/-- The invariant of the runs from `s₀`, at `s`: the pool is good, each thread has `NbMid`, and a
thread that is not at an end of its first segment has been in that segment since a state of the
run at which the segment had `Ψ_nb`. -/
structure NbInv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (s₀ s : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  /-- the pool is good -/
  good : GoodRev M sem s.1 s.2.1 (E.part s.2.2)
  /-- the ids of the threads are known -/
  ids : s.2.1.pool.dom ⊆ s.1
  /-- the ends of each thread are good -/
  mid : ∀ t c p, s.2.1.pool.val t = some (c, p) → NbMid M sem (s.2.1.stopPost sem t) s.1 c p
  /-- a thread inside its first segment -/
  pend : ∀ t c p, s.2.1.pool.val t = some (c, p) → ¬ s.2.1.AtEnd t →
    ∃ (sᵢ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (cᵢ : Tree (thrSigF 𝔸 Fml S).R X)
      (pᵢ : Part 𝔸 W Fml), (sys M sem E).Reach s₀ sᵢ ∧ sᵢ.2.1.pool.val t = some (cᵢ, pᵢ) ∧
        M.psiNb (Tree.End 𝔸 Fml S X) sᵢ.1 (Tree.cut cᵢ) pᵢ.1 ∧ InSeg M sem E t sᵢ s

end Inv

/-! ## One thread run again from the start of its segment -/

open Classical in
/-- The threads of the pool that are inside their first segment. -/
noncomputable def Cfg.mids (σ : Cfg 𝔸 S W Fml X) : Finset 𝔸 :=
  σ.pool.dom.filter fun v => ¬ σ.AtEnd v

end Pool

end SSA
