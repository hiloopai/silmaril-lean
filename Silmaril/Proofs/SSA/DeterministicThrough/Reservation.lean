module

public import Silmaril.SSA.DeterministicThrough.Clean.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolSyncRuns.Thms

/-! Forgetting auxiliary names in Neel Krishnaswami's §7.14 (T3). -/

public section

universe u

namespace SSA.Pool.DeterministicThroughProofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {c c' : Tree (thrSigF A F S).R X}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {K L : Finset A} {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ : Cfg A S W F X}

variable {s : Finset A}

include hw he hs

/-- (T3) Remove a private reservation when the thread is supported by the
remaining names. The endpoint may have changed the table. -/
theorem DetThru.forget (hc : Supports (↑D : Set A) c)
    (h : DetThru M sem (D ∪ s) c p) : DetThru M sem D c p := by
  intro E _ K q t T o sub st fit L σ run empty
  have bigger : K ⊆ K ∪ s := Finset.subset_union_left
  have sub' : D ∪ s ⊆ K ∪ s := Finset.union_subset_union sub subset_rfl
  have known := st.known (hc.mono sub)
  have frozen : (sys M sem E.noMv).SReach (K, Cfg.one T t c p o, q) (L, σ, q) := run
  have lift := ShLeB387.more hw he hs (st.noMv.known (hc.mono sub)) subset_rfl bigger
  obtain ⟨⟨B, τ, q'⟩, path, ⟨π, fix, eq⟩, _⟩ := lift.fin (fun x => x = (σ, q)) false
    ⟨fun _ _ e => Or.inl (by rw [(Prod.mk.inj e).1]; exact empty), fun e => nomatch e⟩
    ⟨_, frozen.reach, rfl, fun e => nomatch e⟩
  have solo := noMv_sreach path
  have same : q' = q := sreach_env solo
  subst q'
  have cfg : π • τ = σ := (Prod.mk.inj eq).1
  have endτ : τ.pool.dom = ∅ := by
    rw [← cfg, Cfg.smul_pool, FMap.smul_dom, Finset.map_eq_empty] at empty
    exact empty
  have replay := (h E _ q t T o sub' (st.mono bigger) fit B τ solo endτ).mono bigger
  have last := Known.reach hw solo.reach ((st.mono bigger).known (hc.mono (sub.trans bigger)))
  have back := ShLeB387.rename hw he hs st.env last (bigger.trans (reach_names solo.reach)) fix L
  rw [cfg, st.state π fix] at back
  exact (ShLeB387.more hw he hs known subset_rfl bigger).trans
    (replay.trans (back.fewer Finset.subset_union_right))

/-- (T3) Both conditional existence and replay survive forgetting names. -/
theorem DetThruDone.forget (hc : Supports (↑D : Set A) c)
    (h : DetThruDone M sem (D ∪ s) c p) : DetThruDone M sem D c p := by
  have replay := DetThru.forget hw he hs hc h.thru
  intro E _ K q t T o sub st fit
  refine ⟨?_, fun L z r run => replay E K q t T o sub st fit L _ run rfl⟩
  rintro ⟨σ, q', empty, L, path⟩
  have bigger : K ⊆ K ∪ s := Finset.subset_union_left
  have lift := ShLeB387.more hw he hs (st.known (hc.mono sub)) subset_rfl bigger
  obtain ⟨⟨B, τ, q''⟩, path', ⟨π, _, done⟩, _⟩ := lift.fin (fun x => x.1.pool.dom = ∅) false
    ⟨fun _ _ e => Or.inl e, fun e => nomatch e⟩ ⟨_, path, empty, fun e => nomatch e⟩
  change (π • τ).pool.dom = ∅ at done
  rw [Cfg.smul_pool, FMap.smul_dom, Finset.map_eq_empty] at done
  obtain ⟨H, z, r, ret⟩ := (h E _ q t T o (Finset.union_subset_union sub subset_rfl)
    (st.mono bigger) fit).1 ⟨τ, q'', done, B, path'⟩
  have frozen : (sys M sem E.noMv).SReach (K ∪ s, Cfg.one T t c p o, q)
    (H, Cfg.oneRet T t z r o, q) := ret
  obtain ⟨J, _, run⟩ := reach_fewer bigger frozen.reach
  exact ⟨J, z, r, noMv_sreach run⟩

end SSA.Pool.DeterministicThroughProofs
