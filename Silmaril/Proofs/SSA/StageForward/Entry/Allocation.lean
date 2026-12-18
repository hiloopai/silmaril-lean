module

public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Defs
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldA.Thms

/-! Visible allocations and the remaining liberal stand-ins.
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

open SSA.Vf0941925.SC.Pool (feo_bstep_least feo_step_N)

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Y}

-- Raw old-thread allocations are visible or consumed. Both are known afterward.
omit [Infinite 𝔸] in
private theorem raw_names (A V : Finset 𝔸) : A ⊆ A \ V ∪ V := by
  intro i hi
  by_cases known : i ∈ V
  · exact Finset.mem_union_right _ known
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, known⟩)

theorem least (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (mv : LbThr M sem E o B N lb o') {sn : Finset 𝔸}
    (hs : Supports (↑sn : Set 𝔸) o.pool) (free : o.free ⊆ sn) :
    ∃ K : Finset 𝔸, K ⊆ sn ∪ B ∪ lb.names ∧ LbThr M sem E o B K lb o' := by
  have bound (A V : Finset 𝔸) (h : V ⊆ sn) : sn ∪ A ⊆ sn ∪ (A \ V) :=
    Finset.union_subset Finset.subset_union_left ((raw_names A V).trans
      (Finset.union_subset Finset.subset_union_right (h.trans Finset.subset_union_left)))
  cases mv with
  | out step empty fresh prod =>
    obtain ⟨K, sub, step'⟩ := feo_bstep_least hW hM hI step hs
    exact ⟨K, sub.trans (Finset.union_subset_union (bound _ _ free) subset_rfl),
      .out step' empty fresh prod⟩
  | own step na fresh prod =>
    exact ⟨_, ((feo_step_N step hs na).trans (bound _ _ free)).trans Finset.subset_union_left,
      .own step na fresh prod⟩

-- An outward table operation cannot consume a stand-in.
theorem consuming (mv : LbThr M sem E o B N lb o') (changed : o'.free ≠ o.free)
    (old : o.pool.lk.dom ∪ o.pool.th.dom ⊆ o.priv ∧ Disjoint o.pool.pool.dom o.pool.out.dom) :
    lb = .quiet ∧ o'.pool.pool.dom ⊆ o.pool.pool.dom ∪ (B ∪ o.free) ∧
    o'.pool.out = o.pool.out ∧ o'.priv ⊆ o.priv ∪ (B ∪ o.free) ∧
    (o'.pool.lk.dom ∪ o'.pool.th.dom ⊆ o'.priv ∧ Disjoint o'.pool.pool.dom o'.pool.out.dom) := by
  cases mv with
  | @out σ σ' g g' q t A N V P l step md _ _ =>
    have ne : A ≠ ∅ := fun h => changed (by change V \ A = V; rw [h, Finset.sdiff_empty])
    cases step with
    | base ht _ _ _ _ _ _ =>
      have ht' := FMap.mem_dom_of_eq_some ht
      unfold Cfg.setThr
      simp only [FMap.dom_insert, Finset.insert_eq_of_mem ht']
      exact ⟨trivial, Finset.subset_union_left, trivial, Finset.subset_union_left, old⟩
    | ret _ => exact (ne rfl).elim
    | stop _ _ _ => exact (ne rfl).elim
    | stopRest _ _ _ _ => exact (ne rfl).elim
    | fork _ _ _ _ _ _ _ => unfold MvLbl.made Lbl.made at md; simp at md
    | node _ kind _ =>
      cases kind <;> first | exact (ne rfl).elim | (unfold MvLbl.made Lbl.made at md; simp at md)
  | @own σ σ' g g' q t A N V P step na _ _ =>
    have ne : A ≠ ∅ := fun h => changed (by change V \ A = V; rw [h, Finset.sdiff_empty])
    refine ⟨rfl, ?_, ?_, Finset.union_subset_union subset_rfl (raw_names A V),
      ((Step.doms step).2.trans (Finset.union_subset_union old.1 subset_rfl)), ?_⟩
    · exact step.pool_dom.trans
        (Finset.union_subset_union subset_rfl (raw_names A V))
    · cases step <;> first | rfl | exact (ne rfl).elim
    · cases step with
      | base ht _ _ _ _ => exact (na _ _ _ _ ht).elim
      | fork ht _ _ _ _ hao _ _ _ =>
        unfold Cfg.setTok Cfg.setThr Cfg.withTbl
        simp only [FMap.dom_insert]
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (FMap.mem_dom_of_eq_some ht))]
        exact Finset.disjoint_insert_left.mpr ⟨hao, old.2⟩
      | newlock ht _ =>
        unfold Cfg.setThr Cfg.withTbl
        simp only [FMap.dom_insert,
          Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)]
        exact old.2
      | _ => exact (ne rfl).elim

theorem confined (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (mv : LbThr M sem E o B N lb o') (given : Disjoint lb.given o.free)
    (conf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) :
    o'.free ⊆ o.free ∧ BigJoin (o'.pool.part (E.part o'.env)) o'.pool.slots o'.prod ∧
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o'.pool ∧ Supports (↑s : Set 𝔸) o'.env ∧
      Disjoint s o'.free := by
  obtain ⟨s, hp, he, hd⟩ := conf
  cases mv with
  | @out σ σ' g g' q t A N V P l step _ _ prod =>
    exact ⟨Finset.sdiff_subset, prod, s ∪ A ∪ lb.given, (step.supports hW hM hI hp).1,
      he.mono (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)),
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hd.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩, given.mono_right Finset.sdiff_subset⟩⟩
  | @own σ σ' g g' q t A N V P step na _ prod =>
    exact ⟨Finset.sdiff_subset, prod, s ∪ A, step.supports_made hW hI hM hp
      (fun k v κ p h => (na k v κ p h).elim), he.mono (Finset.coe_subset.mpr Finset.subset_union_left),
      Finset.disjoint_union_left.mpr ⟨hd.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩⟩

end SSA.Pool.StageForward.Entry.Proofs
