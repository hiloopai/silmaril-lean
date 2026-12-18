module

public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Defs
import Silmaril.Proofs.SSA.StageForward.Entry.Allocation
import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdKey.Thms

/-! The start condition with the remaining stand-ins erased.
The token calculation adapts Krishnaswami’s PoolLazyPreKeep.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-entry.md`. -/

public section

universe u

namespace SSA.Pool.StageForward.Entry.Proofs

open Nom SepAlg
open SSA.SC.Pool (LibSt LbThr)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N G sn D D' : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {σ σ' : Cfg 𝔸 S W Fml Z} {g g' z : Part 𝔸 W Fml}
  {lb : MvLbl 𝔸 W Fml Y} {lz : MvLbl 𝔸 W Fml Z}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
private theorem token_fits (h : FitsAt sem σ g z) :
    tkn z = σ.th.dom ∪ σ.lk.dom ∪ z.2.2.2.dom := by
  have hd : z.2.1.dom = σ.th.dom := by
    ext i
    rw [FMap.mem_dom_iff, FMap.mem_dom_iff, h.agree.hdls i]
    cases σ.th.val i <;> simp
  have hc : z.2.2.1.dom = σ.lk.dom := by
    ext i
    rw [FMap.mem_dom_iff, FMap.mem_dom_iff, h.agree.cells i]
    cases σ.lk.val i <;> simp
  unfold tkn
  rw [hd, hc]

-- Rebuild the free-erased *endpoint*. Erasing before the move
-- would falsely require the consumed names to be fresh.
theorem shadow (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (named : E.Named G) (lib : (SSA.SC.Pool.Env.liberal M sem E F).Named G)
    (pre : PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn) (seen : o.free ⊆ sn)
    (mv : LbThr M sem E o B N lb o') (changed : o'.free ≠ o.free)
    (label : LRel NoRes lz lb) (move : Move sem σ g lz σ' g')
    (prod : BigJoin (o'.pool.part (E.part o'.env)) o'.pool.slots o'.prod)
    (post : g' = (SSA.SC.Pool.Env.liberal M sem E F).part o')
    (known : Known (Env.lazyOf M sem E G Rs F) D' σ' (Sum.inl (LzSt.start S Y g' o' (sn ∪ B ∪ lz.names))))
    (fit : FitsAt sem σ g z) (fresh : Disjoint B D)
    (keys : Disjoint σ.pool.dom o.free)
    (slots : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) :
    PreStart M sem E G Rs F D' σ' g' (LibSt.noFree o') (sn ∪ B ∪ lz.names) := by
  obtain ⟨rfl, pool, out, priv, old⟩ := consuming mv changed pre.libOld
  cases label
  have same := move.quiet_inv.1
  subst σ'
  let K := sn ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names
  have GK : G ⊆ K := pre.seen.2.1.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have so : Supports (↑sn : Set 𝔸) o := by
    obtain ⟨a, b, c, _, e⟩ := LibSt.supports_iff.mp pre.seen.2.2.1
    exact LibSt.supports_iff.mpr ⟨a, b, c, seen, e⟩
  have so' : Supports (↑K : Set 𝔸) o' := (mv.made hW hM hI named pre.seen.2.1 so).1
  obtain ⟨a, b, c, _, e⟩ := LibSt.supports_iff.mp so'
  have stripped : Supports (↑K : Set 𝔸) (LibSt.noFree o') :=
    LibSt.supports_iff.mpr ⟨a, b, c, Finset.empty_subset _, e⟩
  have sg : Supports (↑K : Set 𝔸) g' := post.symm ▸ supports_iff_supp.mpr (lib.supp_part GK so')
  obtain ⟨idle, gp, _, wait, pr, bind, kd, park⟩ := LzSt.supports_iff.mp (supports_lzOf known.state)
  have state : Supports (↑D' : Set 𝔸) (LzSt.start S Y g' (LibSt.noFree o') K) :=
    LzSt.supports_iff.mpr ⟨idle, gp, stripped.mono (Finset.coe_subset.mpr kd), wait, pr, bind, kd, park⟩
  have zd : tkn z ⊆ D := (tkn_subset_supp z).trans (supports_iff_supp.mp
    (Cfg.supports_prod pre.known.pool (pre.seen.2.2.2.mono (Finset.coe_subset.mpr pre.seen.1)) fit.prod))
  have apart : Disjoint (tkn z) o.free := by
    have sub : tkn z ⊆ D \ o.free := SSA.V086d6bf5.SC.Pool.fwdk_bigJoin_sub fit.prod (by
      intro i hi j hj
      obtain ⟨_, _, join⟩ := fit.prod.take hi
      exact Finset.mem_sdiff.mpr ⟨zd (tkn_subset_of_join join hj),
        Finset.disjoint_left.mp (slots i hi) hj⟩)
    exact Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (sub h)).2
  have tk : Disjoint (tkn z) (B ∪ o.free) :=
    Finset.disjoint_union_right.mpr ⟨fresh.symm.mono_left zd, apart⟩
  have pd := FMap.dom_subset_of_supports (Cfg.supports_iff.mp pre.known.pool).2.1
  have ids : Disjoint (B ∪ o.free) σ.pool.dom :=
    Finset.disjoint_union_left.mpr ⟨fresh.mono_right pd, keys.symm⟩
  have token : σ.tok.dom ⊆ tkn z := by
    intro i hi
    obtain ⟨f, hf⟩ := FMap.mem_dom_iff.mp hi
    have hs : Slot.tok i ∈ σ.slots := by unfold Cfg.slots; simp [hi]
    obtain ⟨_, _, join⟩ := fit.prod.take hs
    have h := tkn_subset_of_join join
    change tkn (optTok W i (σ.tok.val i)) ⊆ tkn z at h
    rw [hf] at h
    exact h (by change i ∈ tkn (runTok W i f); exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
  refine ⟨⟨known.env, known.pool, fun π h => congrArg Sum.inl (state π h)⟩,
    ⟨kd, GK, stripped, sg⟩, prod, ⟨D', known.pool, Finset.disjoint_empty_right _⟩,
    ⟨K, a, c, Finset.disjoint_empty_right _⟩, pre.outThr,
    (Finset.disjoint_union_left.mpr ⟨pre.libThr, ids⟩).mono_left pool, ?_,
    (Finset.disjoint_union_left.mpr ⟨pre.libPrivThr, ids⟩).mono_left priv, old,
    Finset.disjoint_empty_right _, Finset.disjoint_empty_right _, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Finset.disjoint_union_right.mp pre.libTok
    change Disjoint σ.tok.dom (o'.pool.pool.dom ∪ o'.pool.out.dom)
    rw [out]
    exact Finset.disjoint_union_right.mpr
      ⟨(Finset.disjoint_union_right.mpr ⟨h₁, tk.mono_left token⟩).mono_right pool, h₂⟩
  · intro w fw
    have runs := Move.whole_runs move fit fw.prod
    change w.2.2.2 = z.2.2.2 at runs
    rw [token_fits fw, runs, ← token_fits fit]
    exact (Finset.disjoint_union_right.mpr ⟨pre.oldTok z fit, tk⟩).mono_right priv

end SSA.Pool.StageForward.Entry.Proofs
