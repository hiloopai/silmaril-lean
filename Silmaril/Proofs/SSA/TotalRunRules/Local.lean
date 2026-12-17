module

public import Silmaril.SSA.TotalRunRules.Progress.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms

/-! Silmaril proof of the local-action sketch in Neel Krishnaswami's total-runs.md §3.1. -/

public section

namespace SSA.TotalRunRules.Proofs

open Nom SepAlg Pool
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A}
  {c : Tree (thrSigF A F S).R X} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (h0 : ∀ a w, M.step a w ≠ some ∅)

include hw h0

/-- In a sound named pool, absence of initial autonomous divergence certifies
each local thread for the universal return post. Only actions of this thread
need be local. The surrounding pool can contain arbitrary siblings. -/
theorem local_total_at {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
    {σ : Cfg A S W F X} {q : E.Q} {t : A} (hk : Known E D σ q)
    (hs : Sound M sem E (D, σ, q)) (ht : σ.pool.val t = some (c, p))
    (loc : Machine.Acts (M.LocalNode F) c) (nd : ¬ (sys M sem E).Div (D, σ, q))
    {lvl : F → ℕ} {m : WithTop ℕ} {O : Finset ℕ} :
    M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) (fun _ _ => ∅) D c p m O := by
  by_contra bad
  -- Keep the same thread and observer. Failure of the total clause either
  -- exposes bottom or selects an outcome to replay in the actual pool.
  apply nd
  refine ⟨fun u => Known E u.1 u.2.1 u.2.2 ∧ Sound M sem E u ∧ ∃ d r,
    u.2.1.pool.val t = some (d, r) ∧ Machine.Acts (M.LocalNode F) d ∧
    ¬ M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) (fun _ _ => ∅) u.1 d r m O,
    ⟨hk, hs, c, p, ht, loc, bad⟩, ?_⟩
  rintro ⟨K, ρ, q'⟩ ⟨known, sound, d, r, thread, acts, fail⟩
  obtain ⟨nf, sup⟩ := sound.thread thread
  rcases Tree.cases d with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .inl ⟨t, r, thread⟩
  · exact (fail (Machine.safeDTot_retRev sup (Set.mem_univ _))).elim
  · right
    obtain ⟨⟨k, v, rfl, ha⟩, next⟩ := acts.node
    obtain ⟨z, fit⟩ := sound.here.fits
    obtain ⟨e, side, je⟩ := Cfg.take_thr fit.prod thread
    have kz : supp z.1 ⊆ K := known.supp_whole fit
    have ke : supp e.1 ⊆ K := by
      rw [hw _ _ _ je.1] at kz
      exact Finset.subset_union_right.trans kz
    have ka : supp (⟨k, v⟩ : S.Act) ⊆ K := by
      rw [ActSig.supp_act]
      exact supp_subset (Machine.supports_arg (S' := thrSigF A F S)
        (k := Sum.inl k) (v := v) (Tree.supports_node_act sup))
    by_contra noStep
    apply fail
    refine Machine.safeDTot_baseRev sup fun f w jf =>
      ⟨(not_thrFault_act nf jf).1, fun _ => h0 _ _, fun B b w' act fresh => ?_⟩
    obtain ⟨h, jh⟩ := (not_thrFault_act nf jf).2 B b w' act fresh
    obtain ⟨R, eq, mem, sub, apart⟩ := act
    obtain ⟨z', R', jz, eq', mem'⟩ :=
      ha.move (not_thrFault_act nf (join_emp _)).1 jf eq mem sub (fresh.mono_right ka)
        apart jh je.1 (fresh.mono_right ke)
    -- W1 keeps fresh names on the owned side and bounds the new reservation.
    have keep : B ⊆ supp (b, z') := by
      rw [supp_prod, hw _ _ _ jh] at sub
      rw [supp_prod, hw _ _ _ jz]
      rw [hw _ _ _ jf] at apart
      intro x hx
      have hsub := sub hx
      have hout := Finset.disjoint_left.mp apart hx
      simp only [Finset.mem_union] at hsub hout ⊢
      tauto
    have move : M.ActStep ⟨k, v⟩ z.1 B b z' := ⟨R', eq', mem', keep, fresh.mono_right kz⟩
    have step := (SStep.mk fit thread side je move jz
      (Finset.disjoint_union_right.mpr ⟨fresh, fresh.mono_right kz⟩)).step
    have subK : K ∪ (supp z.1 ∪ supp (b, z')) ∪ supp z.1 ⊆ K ∪ supp w ∪ supp (b, w') := by
      rw [supp_prod, hw _ _ _ jz, supp_prod, hw _ _ _ jh]
      intro x hx
      have hz := @kz x
      have he := @ke x
      simp only [Finset.mem_union] at hx ⊢
      tauto
    refine ⟨h, jh, ?_⟩
    by_contra badNext
    refine noStep ⟨_, step, Known.step hw known step, sound.step step, κ b, (h, r.2),
      FMap.val_insert_self _ _ _, next b, fun good => ?_⟩
    exact badNext (good.weaken subK (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl))

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  {Q : Finset A → Set (X × Part A W F)}

include he hs

/-- Recover the certificate needed by the scheduling laws at the original
reservation. A fitting start and support of the input part are essential to
this construction. No conclusion about the specified return post is needed. -/
theorem local_total (loc : Machine.Acts (M.LocalNode F) c) (hp : supp p ⊆ D)
    (st : HasStart S X sem D p) (v : ValidRuns M sem Q (fun _ => ∅) D c p)
    (nd : Quiet M sem D c p) :
    M.SafeDTotRev True sem (fun _ => 0) (fun _ _ => Set.univ) (fun _ _ => ∅) D c p ⊤ ∅ := by
  obtain ⟨K, g, t, T, o, sub, start, fit⟩ := st.quiet
  have known := start.known (v.sup.mono (Finset.coe_subset.mpr sub))
  have sound := (ValidRuns.valid hw v sub start (stopOk_empty o) (fit c)).sound
  have good := local_total_at hw h0 known sound (FMap.val_single_self _ _) loc
    (nd K g t T o sub start (fit c)) (lvl := fun _ => 0) (m := ⊤) (O := ∅)
  rw [← Finset.union_eq_right.mpr sub] at good
  have h := Machine.SafeDTotRev.forget_names he hw hs (fun _ _ => rfl)
    (Q₀ := fun _ => Set.univ) (S₀ := fun _ => ∅)
    (fun _ _ _ => Set.smul_set_univ) (fun _ _ _ => Set.smul_set_empty) v.sup hp good
  exact h.conseq (fun _ _ _ _ => trivial) (fun _ _ _ hh => hh.1)

/-- For valid local code, testing every named observer adds nothing to the
quiet test, even at parts with no start. -/
theorem local_noDivAt_iff (loc : Machine.Acts (M.LocalNode F) c) (hp : supp p ⊆ D)
    (v : ValidRuns M sem Q (fun _ => ∅) D c p) :
    NoDivAt M sem (fun _ => ∅) D c p ↔ Quiet M sem D c p := by
  refine ⟨NoDivAt.quiet, fun nd E inst K q t T o sub st ok fit => ?_⟩
  have tot := local_total hw h0 he hs loc hp (HasStart.of_start sub st fit) v nd
  exact NoDivAt.of_total tot E K q t T o sub st ok fit

end SSA.TotalRunRules.Proofs
