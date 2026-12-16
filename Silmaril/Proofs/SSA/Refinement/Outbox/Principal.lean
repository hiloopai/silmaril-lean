module

public import Silmaril.SSA.Refinement.Outbox.Defs
import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms

/-! New Silmaril proof for Neel Krishnaswami's *ssa-v2*, concurrent
refinement §4.11, H3. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
namespace Proofs

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

variable {σ σ' : Pool.Cfg A S W F X} {g : Part A W F} {B N : Finset A}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem survives (h : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (c, p))
    (ht' : σ'.pool.val t = some (c', r)) :
    (∀ x, c ≠ Tree.ret x) ∧ (∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) := by
  cases h with
  | ret | stop | stopRest => simp [Cfg.putOut, Cfg.dropThr, Cfg.dropTok, Cfg.setRest] at ht'
  | base hv _ _ _ _ | fork hv _ _ _ _ _ _ _ _ | join hv _ | detach hv _
  | newlock hv _ | acquire hv _ | release hv _ | destroy hv _ =>
    rw [(Prod.mk.inj (Option.some.inj (ht.symm.trans hv))).1]
    refine ⟨fun _ eq => Tree.ret_ne_node _ _ _ eq.symm, fun _ eq => ?_⟩
    cases congrArg ActSig.Act.kind (Tree.node_act_inj eq)

private def Live (M : Machine A S W) (sem : F → Set (Part A W F))
    (Sp : Finset A → Set (Part A W F)) (t : A) (D : Finset A) (σ : Pool.Cfg A S W F X) :=
  t ∈ D ∧ ∀ c p, σ.pool.val t = some (c, p) → M.SafeDRev sem (fun _ => Set.univ) Sp D c p

private theorem live_mono (hm : Monotone Sp) (hs : Live M sem Sp t s σ) (hd : s ⊆ D) :
    Live M sem Sp t D σ :=
  ⟨hd hs.1, fun c p ht => (hs.2 c p ht).weaken hd (fun _ _ _ => Set.Subset.rfl) (fun _ _ h => hm h)⟩

private theorem live_step (hm : Monotone Sp) (hs : Live M sem Sp t D σ)
    {z : Part A W F} (hf : FitsAt sem σ g z) (h : Step M sem σ g i B N σ') (hd : Disjoint B D) :
    Live M sem Sp t (D ∪ N) σ' := by
  refine ⟨Finset.mem_union_left _ hs.1, fun c' r ht' => ?_⟩
  by_cases eq : t = i
  · subst i
    obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp h.mem_pool
    obtain ⟨hr, he⟩ := survives h ht ht'
    exact h.safe_selfRev ht hf (hs.2 _ _ ht) hd hr he ht'
  · rw [h.pool_val_other eq (Finset.disjoint_right.mp hd hs.1)] at ht'
    exact (live_mono hm hs Finset.subset_union_left).2 _ _ ht'

private theorem live_reach (hm : Monotone Sp) {u v : Finset A × Pool.Cfg A S W F X × E.Q}
    (hr : (sys M sem E).Reach u v) (h : Live M sem Sp t u.1 u.2.1) :
    Live M sem Sp t v.1 v.2.1 := by
  induction hr with
  | refl => exact h
  | tail _ h' ih =>
    rcases h' with hs | ⟨b, he⟩
    · cases hs with
      | mk hf hs hd =>
        exact live_mono hm (live_step hm ih hf hs (hd.mono_right Finset.subset_union_left))
          Finset.subset_union_left
    · cases he with
      | mk _ _ he _ _ =>
        apply live_mono hm _ (Finset.subset_union_left.trans Finset.subset_union_left)
        exact ⟨ih.1, fun _ _ ht => ih.2 _ _ (he.pool_eq ▸ ht)⟩

/-- Keep the principal thread's own stop post instead of weakening it to
the formula allowed by the run token. Its known id cannot be reused. -/
theorem principal (hm : Monotone Sp) (hs : M.SafeDRev sem Post Sp s c p)
    (hd : s ⊆ D) (ht : t ∈ D) {K : Finset A}
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q'))
    (hc : σ.pool.val t = some (c', r)) : M.SafeDRev sem (fun _ => Set.univ) Sp K c' r := by
  apply (live_reach (t := t) hm hr ?_).2 _ _ hc
  refine ⟨ht, fun _ _ h => ?_⟩
  rw [show (Cfg.one T t c p o).pool.val t = some (c, p) from FMap.val_single_self ..] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact hs.weaken hd (fun _ _ _ => Set.subset_univ _) (fun _ _ h => hm h)

end Proofs
end SSA.Refinement.Outbox
