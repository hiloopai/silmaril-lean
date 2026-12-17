module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolResumeStep.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {H : Env A W F Z} {T : Tbl A W F} {t : A} {o : Option F}
  {p r : Part A W F} {q : E.Q} {x : H.Q} {c : Tree (thrSigF A F S).R Z} {z : Z}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Z] in
theorem change_observer {J : Env A W F Z} {y : J.Q}
    {v v' : Finset A × Cfg A S W F Z × H.Q}
    (hs : (sys M sem H).SReach v v') (he : H.part v.2.2 = J.part y) :
    (sys M sem J).SReach (v.1, v.2.1, y) (v'.1, v'.2.1, y) := by
  induction hs with
  | refl => exact .refl
  | @tail w w' hr step ih =>
    have hw : H.part w.2.2 = J.part y := by rw [sreach_env hr]; exact he
    cases step with
    | @mk K σ σ' q s B N a hf ht hd =>
      change H.part q = J.part y at hw
      rw [hw] at hf ht
      exact ih.tail (EStep.mk (part := J.part) hf ht hd)

-- Strengthen Krishnaswami's follow_reach to equality of the reservations
-- when all prefix states are known. Skipping a return loses no names.
omit [MulAction (FinPerm A) E.Q] [Nominal A Y] in
private theorem follow_known (hW : NomSepAlg.W1 A W) [MulAction (FinPerm A) H.Q]
    {v v' : Finset A × Cfg A S W F Z × H.Q}
    (hr : (sys M sem H).SReach v v') (known : Known H v.1 v.2.1 v.2.2)
    (hg : H.part v.2.2 = E.part q) {τ : Cfg A S W F Y} {τ₀ : Cfg A S W F Z}
    (hU : Unret v.2.1.out.dom v.2.1 τ₀) (hR : PRel (Cont d) NoRes τ₀ τ) :
    ∃ τ' τ₀', Unret v'.2.1.out.dom v'.2.1 τ₀' ∧ PRel (Cont d) NoRes τ₀' τ' ∧
      (sys M sem E).SReach (v.1, τ, q) (v'.1, τ', q) := by
  induction hr with
  | refl => exact ⟨τ, τ₀, hU, hR, .refl⟩
  | @tail w _ hr step ih =>
    obtain ⟨τ', τ₀', hU', hR', hsr⟩ := ih
    have kw := Known.reach hW (Sys.SReach.reach hr) known
    have hw : H.part w.2.2 = E.part q := by rw [sreach_env hr]; exact hg
    cases step with
    | @mk K σ σ' x s B N a hf ht hd =>
      have ha : supp a.1 ⊆ K := kw.supp_whole hf
      change H.part x = E.part q at hw
      change Unret σ.out.dom σ τ₀' at hU'
      rw [hw] at hf ht
      have hs := Finset.disjoint_left.mp hf.out ht.mem_pool
      by_cases ret : ∃ y p, σ.pool.val s = some (Tree.ret y, p)
      · obtain ⟨y, p, hp⟩ := ret
        obtain ⟨_, rfl, rfl⟩ := ht.ret_inv hp
        refine ⟨τ', τ₀', hU'.ret hp hs (FMap.val_eq_none hs), hR', ?_⟩
        simpa only [Finset.union_empty, Finset.union_eq_left.mpr ha] using hsr
      · have hnr : ∀ y p, σ.pool.val s ≠ some (Tree.ret y, p) :=
          fun y p eq => ret ⟨y, p, eq⟩
        obtain ⟨α, hα, hu⟩ := ht.unret hU' hf hnr
        obtain ⟨β, hβ, hrβ⟩ := Step.rel hR' hα fun a b p h₁ h₂ hn => by
          obtain ⟨b', hb', eq⟩ := hR'.thr h₁
          obtain rfl : b' = b := (Prod.mk.inj (Option.some.inj (hb'.symm.trans h₂))).1
          rw [show b' = Tree.bind a d from eq]
          exact head_cont d hn fun y hy => hnr y p (hy ▸ (hU'.same s hs).1.symm.trans h₁)
        exact ⟨β, α, hu, hrβ, hsr.tail (EStep.mk (part := E.part) (hR'.fitsAt_iff.mpr (hU'.fitsAt hf)) hβ hd)⟩

omit [MulAction (FinPerm A) E.Q] [Nominal A Y] in
theorem follow_done (hW : NomSepAlg.W1 A W) [MulAction (FinPerm A) H.Q]
    (hs : (sys M sem H).SReach (D, Cfg.one T t c p o, x) (K, Cfg.oneRet T t z r o, x))
    (hk : Known H D (Cfg.one T t c p o) x) (hg : H.part x = E.part q) :
    (sys M sem E).SReach (D, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) := by
  rw [← Cfg.one_dropThr_putOut T t (Tree.ret z) r r o z] at hs
  obtain ⟨_, _, hu, hp, hr⟩ := follow_known (d := d) hW hs hk hg (Unret.refl _) prel_one_bind
  rw [done_cont hu hp] at hr
  exact hr

end SSA.Pool.DoneBind.Proofs
