module

public import Silmaril.SSA.Refinement.Outbox.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyAbsorb.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms

/-! A sequencing argument for Neel Krishnaswami's *ssa-v2*, concurrent
invariant safety §1.4. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.NaturalOrder.Proofs

open Nom SepAlg Pool Outbox
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s D K : Finset A} {q q' : E.Q} {t i : A} {T : Tbl A W F} {o : Option F}
  {p r g : Part A W F} {x : X} {σ τ : Pool.Cfg A S W F X}
  {c : Tree (thrSigF A F S).R X} {k : X → Tree (thrSigF A F S).R X}
  {P Q : Set (X × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] in
/-- A post on every reachable outbox also bounds each live return.
Executing that one unmarked step needs no scheduling hypothesis. -/
theorem live_return [MulAction (FinPerm A) E.Q] {Sp : Finset A → Set (Part A W F)}
    (hv : Returns M sem (fun _ => P) Sp s c p)
    (hd : s ⊆ D) (he : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q'))
    (fit : Fits sem σ (E.part q')) (ht : σ.pool.val i = some (Tree.ret x, r)) :
    i = t ∧ (x, r) ∈ P := by
  obtain ⟨z, hz⟩ := fit
  have st : (sys M sem E).step (K, σ, q')
      (K ∪ ∅ ∪ supp z.1, (σ.dropThr i).putOut i x r, q') :=
    .mk hz (.ret ht) (Finset.disjoint_empty_left _)
  exact hv E D q t T o hd he ho hf _ _ _ (hr.tail (.inl st)) i x r (FMap.val_insert_self ..)

private theorem initial (hs : M.SafeDRev sem (fun _ => Q) (fun _ => ∅) s c p)
    (hd : s ⊆ D) (hf : Fits sem (Cfg.one T t c p o) g) :
    KeptRev M sem t (fun _ => Q) D (Cfg.one T t c p o) g := by
  refine ⟨⟨hf, fun i e r hi => ?_⟩, fun _ _ _ h => by cases h⟩
  by_cases hi' : i = t
  · subst i
    rw [show (Cfg.one T t c p o).pool.val t = some (c, p) from FMap.val_single_self ..] at hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
    exact hs.weaken hd (fun _ _ _ _ h => ⟨rfl, h⟩) (fun _ _ _ _ h => h.elim)
  · rw [show (Cfg.one T t c p o).pool.val i = none from FMap.val_single_of_ne hi' _] at hi
    cases hi

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] in
/-- Before the continuation starts, fault and frame tests see only the root. -/
private theorem roots
    (h : ∀ i a κ p, σ.pool.val i = some (Tree.node a κ, p) →
      ∃ κ', τ.pool.val i = some (Tree.node a κ', p))
    (ht : τ.tok = σ.tok)
    (hp : ∀ z, BigJoin (σ.part g) σ.slots z → BigJoin (τ.part g) τ.slots z)
    (hf : ¬ Fault M sem τ g) (hl : Local M K τ)
    (hs : StopBound (fun _ => ∅) t K τ) :
    ¬ Fault M sem σ g ∧ Local M K σ ∧ StopBound (fun _ => ∅) t K σ := by
  refine ⟨?_, ?_, ?_⟩
  · intro bad
    apply hf
    cases bad with
    | base hi hz hn => exact .base (h _ _ _ _ hi).choose_spec (hp _ hz) hn
    | fork hi hn => exact .fork (h _ _ _ _ hi).choose_spec hn
    | stop hi hn => exact .stop (h _ _ _ _ hi).choose_spec (ht ▸ hn)
    | join hi hn => exact .join (h _ _ _ _ hi).choose_spec hn
    | detach hi hn => exact .detach (h _ _ _ _ hi).choose_spec hn
    | newlock hi hn => exact .newlock (h _ _ _ _ hi).choose_spec hn
    | acquire hi hn => exact .acquire (h _ _ _ _ hi).choose_spec hn
    | release hi hn => exact .release (h _ _ _ _ hi).choose_spec hn
    | destroy hi hn => exact .destroy (h _ _ _ _ hi).choose_spec hn
  · exact fun i k v κ p hi => hl i k v _ p (h _ _ _ _ hi).choose_spec
  · exact fun κ p hi => hs _ p (h _ _ _ _ hi).choose_spec

/-- Retain the principal's empty stop post even when its run token permits a stop.
The fresh set of a step excludes the principal's known id. -/
private def Live (M : Machine A S W) (sem : F → Set (Part A W F)) (t : A) (K : Finset A)
    (σ : Pool.Cfg A S W F X) : Prop :=
  t ∈ K ∧ ∀ e r, σ.pool.val t = some (e, r) →
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) K e r

private theorem live_mono (h : Live M sem t K σ) (hd : K ⊆ D) : Live M sem t D σ :=
  ⟨hd h.1, fun e r ht => (h.2 e r ht).weaken hd (fun _ _ _ => Set.Subset.rfl)
    (fun _ _ _ => Set.Subset.rfl)⟩

private theorem live_step {B N : Finset A} {z : Part A W F} (hf : FitsAt sem σ g z)
    (st : Step M sem σ g i B N τ) (hd : Disjoint B K) (h : Live M sem t K σ) :
    Live M sem t (K ∪ N) τ := by
  refine ⟨Finset.mem_union_left _ h.1, fun e r ht => ?_⟩
  by_cases eq : t = i
  · subst i
    obtain ⟨⟨b, w⟩, hb⟩ := FMap.mem_dom_iff.mp st.mem_pool
    have hs := h.2 b w hb
    apply st.safe_selfRev hb hf hs hd _ (fun _ he => hs.unfold.stop _ he) ht
    intro x hx
    subst b
    cases st with
    | ret => simp [Cfg.putOut, Cfg.dropThr] at ht
    | base hv _ _ _ _ | fork hv _ _ _ _ _ _ _ _ | join hv _ | detach hv _
    | newlock hv _ | acquire hv _ | release hv _ | destroy hv _ | stop hv _ _ _ | stopRest hv _ _ _ _ =>
      exact Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (hb.symm.trans hv))).1
  · rw [st.pool_val_other eq (Finset.disjoint_right.mp hd h.1)] at ht
    exact (live_mono h Finset.subset_union_left).2 _ _ ht

private abbrev St (S : ActSig.{u}) (E : Pool.Env A W F X) :=
  Finset A × Pool.Cfg A S W F X × E.Q

/-- Until the prefix returns, replace just the principal's live tree
by the corresponding prefix subtree. At the first return the continuation
is safe, so ordinary pool preservation takes over. -/
private def Along (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (t : A) (k : X → Tree (thrSigF A F S).R X) (Q : Set (X × Part A W F))
    (w v : St S E) : Prop :=
  (∃ e r, v.2.1.pool.val t = some (Tree.bind e k, r) ∧ Tree.ChildStops e ∧
    (∀ x, e ≠ Tree.ret x) ∧ w.1 ⊆ v.1 ∧
    (sys M sem E).Reach w (v.1, v.2.1.setThr t e r, v.2.2)) ∨
  (KeptRev M sem t (fun _ => Q) v.1 v.2.1 (E.part v.2.2) ∧ Live M sem t v.1 v.2.1)

private theorem along [MulAction (FinPerm A) E.Q]
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) s c p)
    (hc : Tree.ChildStops c) (hv : Returns M sem (fun _ => P) (fun _ => ∅) s c p)
    (hk : ∀ K, s ⊆ K → ∀ x r, (x, r) ∈ P → M.SafeDRev sem (fun _ => Q) (fun _ => ∅) K (k x) r)
    (hd : s ⊆ D) (he : Start E D T t p o q) (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    {v : St S E} (hr : (sys M sem E).Reach (D, Cfg.one T t (c.bind k) p o, q) v) :
    Along M sem E t k Q (D, Cfg.one T t c p o, q) v := by
  have hK := initial hs hd hf
  have ready {K : Finset A} {σ : Pool.Cfg A S W F X} {q' : E.Q} {e r}
      (ht : σ.pool.val t = some (Tree.bind e k, r)) (hch : Tree.ChildStops e) (hD : D ⊆ K)
      (hw : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ.setThr t e r, q')) :
      Along M sem E t k Q (D, Cfg.one T t c p o, q) (K, σ, q') := by
    by_cases h : ∃ x, e = Tree.ret x
    · obtain ⟨x, rfl⟩ := h
      rw [Tree.ret_bind] at ht
      have hit : (σ.setThr t (Tree.ret x) r).pool.val t = some (Tree.ret x, r) :=
        FMap.val_insert_self ..
      have kept := KeptRev.reach (fun _ _ _ => Set.Subset.rfl) hw hK
      have hx := live_return hv hd he (stopOk_empty _) hf hw kept.good.fits hit
      have next := hk K (hd.trans hD) x r hx.2
      have hg := kept.good.only_setThr hit next
      rw [Cfg.setThr_setThr, Cfg.setThr_self ht] at hg
      refine .inr ⟨⟨hg, ?_⟩, hD he.id, ?_⟩
      · intro i y p' hi
        have eq := (kept.out i y p' hi).1
        subst i
        exact (Finset.disjoint_left.mp hg.fits.choose_spec.out
          (FMap.mem_dom_of_eq_some ht) (FMap.mem_dom_of_eq_some hi)).elim
      · intro e' r' ht'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht'.symm.trans ht))
        exact next.weaken (Finset.Subset.refl _) (fun _ _ _ => Set.subset_univ _)
          (fun _ _ _ => Set.Subset.rfl)
    · exact .inl ⟨e, r, ht, hch, fun x hx => h ⟨x, hx⟩, hD, hw⟩
  induction hr with
  | refl =>
    apply ready (FMap.val_single_self ..) hc (Finset.Subset.refl _)
    rw [Cfg.one_setThr']
    exact .refl _
  | tail _ h' ih =>
    rcases h' with st | ⟨b, mv⟩
    · cases st with
      | @mk K σ τ q' i B N z fit st fresh =>
        rcases ih with ⟨e, r, ht, hch, hn, hD, hw⟩ | ⟨kept, live⟩
        · have dk := hD.trans (Finset.subset_union_left (s₂ := N) |>.trans
            (Finset.subset_union_left (s₂ := supp z.1)))
          have fit' := (fitsAt_setThr_tree (c' := e) ht).mpr fit
          by_cases eq : i = t
          · subst i
            have hp := principal monotone_const hs hd he.id hw (FMap.val_insert_self ..)
            obtain ⟨a, κ, b, r', heq, ht', st'⟩ := st.cont (k' := Tree.ret) ht hn
              (fun _ eq => hp.unfold.stop _ eq)
              (fun _ _ _ eq => (eq ▸ hch).child.bind_eq _ _)
            rw [Tree.bind_ret, Tree.bind_ret] at st'
            exact ready ht' ((heq ▸ hch).sub b) dk (hw.tail (.inl (.mk fit' st' fresh)))
          · obtain ⟨st', ht'⟩ := st.setTree ht eq e
            exact ready ht' hch dk (hw.tail (.inl (.mk fit' st' fresh)))
        · exact .inr ⟨kept.sys_step (fun _ _ _ => Set.Subset.rfl) (.mk fit st fresh),
            live_mono (live_step fit st (fresh.mono_right Finset.subset_union_left) live)
              Finset.subset_union_left⟩
    · cases mv with
      | mk fit move mv fit₁ fresh =>
        rcases ih with ⟨e, r, ht, hch, hn, hD, hw⟩ | ⟨kept, live⟩
        · have ht' := mv.pool_eq.symm ▸ ht
          have hm := mv.setThr (FMap.mem_dom_of_eq_some ht) e r
          obtain ⟨z₁, f₁⟩ := fit₁
          exact ready ht' hch (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
            (hw.tail (.inr ⟨b, .mk ((fitsAt_setThr_tree ht).mpr fit) move hm
              ⟨z₁, (fitsAt_setThr_tree ht').mpr f₁⟩ fresh⟩))
        · refine .inr ⟨kept.sys_move (fun _ _ _ => Set.Subset.rfl) (.mk fit move mv fit₁ fresh), ?_⟩
          apply live_mono _ (Finset.subset_union_left.trans Finset.subset_union_left)
          exact ⟨live.1, fun _ _ ht => live.2 _ _ (mv.pool_eq ▸ ht)⟩

theorem valid_bind (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) s c p)
    (hc : Tree.ChildStops c) (hv : Returns M sem (fun _ => P) (fun _ => ∅) s c p)
    (hk : ∀ K, s ⊆ K → ∀ x r, (x, r) ∈ P → M.SafeDRev sem (fun _ => Q) (fun _ => ∅) K (k x) r)
    (sup : Supports (↑s : Set A) (c.bind k)) :
    Valid M sem (fun _ => Q) (fun _ => ∅) s (c.bind k) p := by
  refine ⟨sup, ?_, ?_⟩
  · intro E inst D q t T o hd he ho hf K σ q' hr i x w hi
    have fit : Fits sem (Cfg.one T t c p o) (E.part q) := fits_one_iff.mp hf
    rcases along hs hc hv hk hd he fit hr with ⟨e, r, ht, _, _, _, hw⟩ | ⟨h, _⟩
    · have eq := (hv E D q t T o hd he ho fit _ _ _ hw i x w hi).1
      subst i
      have good := GoodRev.reach hw (good_one_of_safeDRev hs hd ho fit)
      exact (Finset.disjoint_left.mp good.fits.choose_spec.out
        (FMap.mem_dom_of_eq_some (FMap.val_insert_self ..)) (FMap.mem_dom_of_eq_some hi)).elim
    · exact h.out _ _ _ hi
  · intro E inst D q t T o hd he ho hf K σ q' hr
    have fit : Fits sem (Cfg.one T t c p o) (E.part q) := fits_one_iff.mp hf
    rcases along hs hc hv hk hd he fit hr with ⟨e, r, ht, _, hn, _, hw⟩ | ⟨h, live⟩
    · obtain ⟨nf, loc, stop⟩ :=
        (valid_of_returns monotone_const hs hv).prefixes E D q t T o hd he ho fit _ _ _ hw
      refine roots (τ := σ.setThr t e r) ?_ rfl (fun _ hz => (prod_setThr_tree ht).mpr hz) nf loc stop
      intro i a κ p' hi
      by_cases eq : i = t
      · subst i
        obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hi))
        obtain ⟨κ', heq, _⟩ := Tree.bind_eq_node hn eq
        subst e
        exact ⟨κ', FMap.val_insert_self ..⟩
      · exact ⟨κ, (FMap.val_insert_of_ne _ eq _).trans hi⟩
    · refine ⟨h.good.not_fault, ?_, fun κ r ht _ _ => (live.2 _ _ ht).unfold.stop κ rfl⟩
      intro i a v κ r hi f w hj
      obtain ⟨hn, ha⟩ := (h.good.safe i _ r hi).unfold.base a v κ rfl f w hj
      exact ⟨hn, fun B b w' st hd => (ha B b w' st hd).imp fun _ h => h.1⟩

end SSA.Refinement.NaturalOrder.Proofs
