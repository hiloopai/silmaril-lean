module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Defs
public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Match

/-! Transfer every well-founded test in Krishnaswami's standard model.
A conjunction is tested at the common input before conversion. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs.Multiple

open Nom SepAlg Machine Pool Designated.SC.Std Sys.MarkRank
open scoped ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Watch A Y} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {D s : Finset A} {σ : Scene A Y} {w : (thr A).Tr Y} {t : A} {p g : State A}
  {P : Set (X × State A)} {Q : Set (Z × State A)} {x : X}
  (c : Arrow s (known P) (branch Y (known P))) (d : Arrow s (known Q) (branch Y (known Q)))
  (a : LocalMap s P Q) (sq : Arrow.Below (c.seq a.lift.edge) (a.lift.seq d))

-- The cut can be extended before choosing the conversion outcome.
-- Only cuts with an infinitely marked suffix need an empty endpoint.
def Finishes (s : Finset A) (P : Set (X × State A)) (b : X → (thr A).Tr (Y ⊕ X)) : Prop :=
  ∀ (E : Watch A (Y ⊕ X)) [MulAction (FinPerm A) E.Q] D T t x p o q,
    s ∪ supp x ⊆ D → (x, p) ∈ P → Start E D T t p o q →
    Fits (thr A).sem (Cfg.one T t (b x) p o) (E.part q) →
    ∀ n : ℕ, ∃ m ≥ n, ∀ V σ r y w,
      (system E).Reach (D, Cfg.one T t (Tree.rounds b m x) p o, q) (V, σ, r) →
      σ.out.val t = some (Sum.inr y, w) → Known E V σ r →
      GoodRev (model A).Mt (thr A).sem V σ (E.part r) → (system E).Inf (V, σ, r) →
      ∃ U τ, (system E).SReach (V, σ, r) (U, τ, r) ∧ τ.out = σ.out ∧
        τ.pool.dom = ∅ ∧ (system E).Inf (U, τ, r)

theorem Finishes.drained {b : X → (thr A).Tr (Y ⊕ X)} (h : DrainedBatches s P b) : Finishes s P b := by
  intro E _ D T t x p o q names mem st fit n
  obtain ⟨m, large, done⟩ := h E D T t x p o q names mem st fit n
  exact ⟨m, large, fun V σ r y w path out _ _ tail =>
    ⟨V, σ, .refl, rfl, done V σ r y w path out, tail⟩⟩

include sq

private theorem after_batch (n : ℕ) (sub : s ⊆ D)
    (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X)) (m : (x, p) ∈ known P D)
    (ht : σ.pool.val t = some (w, p)) (kn : Known E D σ q)
    (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g)
    (yes : (system ((E.resume (model A).Mt (thr A).sem (resume (a.lift.seq d.loop)).run
      fun _ => False).gate fun _ => False)).Inf (beginAt E D σ t ((batches c n).run x) p g q)) :
    (system E).Inf (D, σ.setThr t ((a.lift.seq d.loop).run x) p, q) := by
  let l := (batches c n).seq (resume (a.lift.seq d.loop))
  have cmp := ((batches_le c d a.lift sq n).post (resume d.loop))
  rw [Arrow.assoc, shift, Arrow.assoc, batch_go] at cmp
  have start := split_brelD16 (d := (resume (a.lift.seq d.loop)).run) ht gd.fits side
    (Finset.Subset.refl D) (Cfg.ids_of_supportsD16 kn.pool) ((batches c n).run x)
  have inf := unflag start yes
  have safe := l.safe D x p sub hx m
  have safe' := (a.lift.seq d.loop).safe D x p sub hx m
  have hit : (σ.setThr t (l.run x) p).pool.val t = some (l.run x, p) := FMap.val_insert_self ..
  have le := (cmp D x p sub hx m).poolLeR Heap.w1 pers mt_equivariant mt_noInvent (thr A).sem_smul
    subset_rfl hit (kn.setThr ht safe.supports) (GoodRev.sound (gd.setThr ht safe subset_rfl (stopOk_empty _)))
    (by rw [Cfg.setThr_setThr]; exact GoodRev.sound (gd.setThr ht safe' subset_rfl (stopOk_empty _))) (stopOk_empty _)
  rw [Cfg.setThr_setThr] at le
  exact le.le.infs inf

theorem lift_finished (drain : Finishes s P c.run) (k : Test)
    (sub : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X)) (m : (x, p) ∈ known P D)
    (ht : σ.pool.val t = some (w, p)) (kn : Known E D σ q)
    (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (yes : (system E).Inf (D, σ.setThr t (c.loop.run x) p, q)) :
    Pass (system E) k (D, σ.setThr t ((a.lift.seq d.loop).run x) p, q) := by
  induction k generalizing D q σ w p x with
  | all _ ks ih => exact fun i => ih i sub hx m ht kn gd yes
  | more k ih =>
    obtain ⟨g, side⟩ := split_sideD16 ht gd.fits
    obtain ⟨N, enough⟩ := ready c sub ht kn gd side hx m yes
    have st := start_gate c sub ht kn side
    obtain ⟨n, large, empty⟩ := drain (gate E c.run) D _ t x p _ _ (Finset.union_subset sub
      (SSA.Ref.supp_of_supports_ret hx)) m.1 st (split_fitsD16 ht gd.fits side _) N
    have agree := gate_agree (E := E) (M := (model A).Mt) (sem := (thr A).sem) (d := Tree.go c.run)
      (d' := (resume (a.lift.seq d.loop)).run) (fun _ => rfl) (fun _ => False) (fun _ => False)
    rcases agree.inf (enough n large) with same | ⟨v, path, _, ⟨flag, i, b, r, out⟩, tail⟩
    · exact inf_iff.mp (after_batch c d a sq n sub hx m ht kn gd side same) _
    have fl := flag.resolve_right id
    have safe := (batches c n).safe D x p sub hx m
    have valid := safe.validRuns (fun _ _ i => (branch Y (known P)).monotone i) (fun _ _ _ => subset_rfl)
    have init := valid.valid Heap.w1 (Finset.Subset.refl D) st (stopOk_empty _) (split_fitsD16 ht gd.fits side _)
    have only (u : GState E X) (hr : (system (gate E c.run)).Reach (beginAt E D σ t ((batches c n).run x) p g q) u)
        (j : A) (hj : j ∈ u.2.1.out.dom) : j = t := by
      obtain ⟨⟨y, z⟩, h⟩ := FMap.mem_dom_iff.mp hj
      exact ((init.reach hr).here.2.out j y z h).1
    obtain ⟨eq, mem⟩ := (init.reach path).here.2.out i _ _ out
    subst i
    have good := good_one_of_safeDRev (safe.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
      (Finset.Subset.refl D) (stopOk_empty _) (split_fitsD16 ht gd.fits side _)
    -- Finish before merging. The observer still has its mark and the
    -- original root's outbox is unchanged. Recompute names at this endpoint.
    obtain ⟨v, path, fl, out, drained, tail⟩ :
        ∃ v : GState E X,
          (system (gate E c.run)).Reach (beginAt E D σ t ((batches c n).run x) p g q) v ∧
          v.2.2.2 = true ∧ v.2.1.out.val t = some (Sum.inr b, r) ∧
          v.2.1.pool.dom = ∅ ∧ (system (gate E c.run)).Inf v := by
      obtain ⟨U, τ, steps, same, done, yes⟩ := empty _ _ _ _ _ path out
        (Known.reach Heap.w1 path (st.known safe.supports)) (GoodRev.reach path good) tail
      exact ⟨(U, τ, v.2.2), path.trans steps.reach, fl, same ▸ out, done, yes⟩
    have mem := ((init.reach path).here.2.out t _ _ out).2
    have kv := Known.reach Heap.w1 path (st.known safe.supports)
    obtain ⟨_, hb, hp⟩ := Cfg.supports_out kv.pool out
    have sx : Supports (↑v.1 : Set A) (Tree.ret b : (thr A).Tr X) :=
      supports_ret_selfD16 fun π fix => Sum.inr.inj ((supports_iff_supp.mpr hb) π fix)
    have base := sub.trans (reach_names path)
    -- Merge the original prefix to use the induction hypothesis at its actual feedback.
    have start := split_brelD16 (d := Tree.go c.run) ht gd.fits side (Finset.Subset.refl D)
      (Cfg.ids_of_supportsD16 kn.pool) (Tree.rounds c.run n x)
    rw [Tree.rounds_go] at start
    obtain ⟨_, _, ⟨U, ρ, q'⟩, h₁, mv, h₂, br⟩ := marked start path rfl fl
    have reach := (h₁.trans (.move mv)).trans h₂
    have loopSafe := c.loop.safe D x p sub hx m
    have kr := Known.reach Heap.w1 reach (kn.setThr ht loopSafe.supports)
    have gr := GoodRev.reach reach (gd.setThr ht loopSafe subset_rfl (stopOk_empty _))
    obtain ⟨eq, split⟩ := joined_scene br drained (only _ path) out
    have atRoot : (solo v.2.1 t (c.loop.run b) r).pool.val t = some (c.loop.run b, r) := FMap.val_single_self ..
    have root := split.pool.left atRoot
    have names : U ⊆ v.1 := br.subD16
    have rest : (system E).Inf (v.1, ρ.setThr t (c.loop.run b) r, q') := by
      rw [Cfg.setThr_self root]
      exact (more_sim Heap.w1 mt_equivariant (thr A).sem_smul kr.env v.1).inf
        (moreRel_one kr names) (unflag br tail)
    have known' := kr.mono names
    have good' := gr.mono names
    have choose := ih base sx mem root known' good' rest
    have ok := (a.lift.seq d.loop).safe v.1 b r base sx mem
    obtain ⟨y, h, ex, done⟩ := choose_exit (E := E) (t := t) (f := d.loop.run) (a.all mem.1)
      ⟨_, a.sup.apply b, Finset.disjoint_empty_left _⟩ (known'.setThr root ok.supports)
      (good'.setThr root ok subset_rfl (stopOk_empty _)) (FMap.val_insert_self ..) choose
    rw [Cfg.setThr_setThr] at done
    -- The outcome can depend on k. Match it through the batch order.
    obtain ⟨u₁, u₂, V, μ, pre, hit, post, matched⟩ :=
      match_exit c d a sq sub hx m ht kn gd side path only fl out drained mem.1 ex
    have fresh := split.pool.right_none atRoot
    have token := split.tokR t (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some atRoot))
    have update := split.setThr_left fresh token (d.loop.run y) (h, r.2)
    rw [solo_set] at update
    have same := matched.func update
    rw [same, ← eq] at post
    exact ⟨u₁, u₂, pre, hit, pass_of_reach k post (done V)⟩

theorem lift_marks (drain : DrainedBatches s P c.run) (k : Test)
    (sub : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X)) (m : (x, p) ∈ known P D)
    (ht : σ.pool.val t = some (w, p)) (kn : Known E D σ q)
    (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (yes : (system E).Inf (D, σ.setThr t (c.loop.run x) p, q)) :
    Pass (system E) k (D, σ.setThr t ((a.lift.seq d.loop).run x) p, q) :=
  lift_finished c d a sq (Finishes.drained drain) k sub hx m ht kn gd yes

end
end SSA.LoopConversion.SilentTransfer.Proofs.Multiple
