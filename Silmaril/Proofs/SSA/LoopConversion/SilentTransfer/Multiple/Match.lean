module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Endpoint

/-! Match any private conversion exit by the ends test for a batch.
The target reading contains at least one genuine observer mark. -/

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
  (sub : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X)) (m : (x, p) ∈ known P D)
  (ht : σ.pool.val t = some (w, p))
  (kn : Known E D σ q) (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
  (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g)
  {n : ℕ} {v : GState E X} {b : X} {r : State A}

include sq sub hx m ht kn gd side

theorem match_exit
    (path : (system (gate E c.run)).Reach (beginAt E D σ t ((batches c n).run x) p g q) v)
    (only : ∀ u, (system (gate E c.run)).Reach (beginAt E D σ t ((batches c n).run x) p g q) u →
      ∀ j ∈ u.2.1.out.dom, j = t)
    (fl : v.2.2.2 = true) (out : v.2.1.out.val t = some (Sum.inr b, r)) (drain : v.2.1.pool.dom = ∅)
    (mem : (b, r) ∈ P) {y : Z} {h : Heap A} (ex : Ex (a.run b) r.1 y h) :
    ∃ u₁ u₂ U ρ, (system E).Reach (D, σ.setThr t ((a.lift.seq d.loop).run x) p, q) u₁ ∧
      (system E).move u₁ true u₂ ∧ (system E).Reach u₂ (U, ρ, v.2.2.1.2.2) ∧
      Split ρ (solo v.2.1 t (d.loop.run y) (h, r.2)) v.2.2.1.1 := by
  let test := gate E d.run
  let l := (batches c n).seq a.lift.edge
  let k := a.lift.seq (batches d n)
  have st := start_gate c sub ht kn side
  have s' := start_gate d sub ht kn side
  have ok := st.known ((batches c n).safe D x p sub hx m).supports
  let init := Cfg.one σ.toTbl t (l.run x) p (σ.tok.val t)
  have held : Held a.lift.edge.run (Cfg.one σ.toTbl t ((batches c n).run x) p (σ.tok.val t)) init :=
    ⟨_, Unret.refl _, prel_singleD16 _ _ _ _ rfl⟩
  obtain ⟨_, ⟨_, un, pr⟩, reach⟩ := held_reach (d := d.run) ok st.id only held path (FMap.mem_dom_of_eq_some out)
  rw [returned un pr drain (only _ path) out] at reach
  let f := fun y : Z => (Tree.ret (Sum.inr y) : (thr A).Tr (Y ⊕ Z))
  let live := solo v.2.1 t (Tree.bind (Tree.thrF (a.run b)) f) r
  let last := solo v.2.1 t (f y) (h, r.2)
  change (system test).Reach (beginAt E D σ t (l.run x) p g q) (v.1, live, v.2.2) at reach
  have safe := (l.safe D x p sub hx m).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  have fit := split_fitsD16 ht gd.fits side (l.run x)
  have good := good_one_of_safeDRev safe (Finset.Subset.refl _) (stopOk_empty _) fit
  have kg := Known.reach Heap.w1 reach (s'.known safe.supports)
  have endH := replay_exit (E := test) (σ := live) (f := f) (p := r) (a.all mem)
    ⟨_, a.sup.apply b, Finset.disjoint_empty_left _⟩ kg (GoodRev.reach reach good) (FMap.val_single_self ..) ex
  rw [show live.setThr t (f y) (h, r.2) = last from solo_set ..] at endH
  have before := reach.trans endH.reach
  let dest := (last.dropThr t).putOut t (Sum.inr y) (h, r.2)
  have empty : dest.pool.dom = ∅ := by
    change ((FMap.single t _).erase t).dom = ∅
    simp
  obtain ⟨z, wf⟩ := (GoodRev.reach before good).fits
  have stop : (system test).step (v.1, last, v.2.2) (v.1 ∪ ∅ ∪ supp z.1, dest, v.2.2) :=
    .mk wf (.ret (FMap.val_single_self ..)) (Finset.disjoint_empty_left _)
  have le := batches_le c d a.lift sq n D x p sub hx m
  obtain ⟨_, V, matched⟩ := le.shows.ends test D _ _ _ _ subset_rfl s' (stopOk_empty _) fit dest v.2.2
    ⟨empty, _, before.trans (.step stop)⟩
  have start := split_brelD16 (d := Tree.go d.run) ht gd.fits side (Finset.Subset.refl D)
    (Cfg.ids_of_supportsD16 kn.pool) (k.run x)
  have key : Tree.bind (k.run x) (Tree.go d.run) = (a.lift.seq d.loop).run x := by
    change ((a.lift.seq (batches d n)).seq (resume d.loop)).run x = _
    rw [Arrow.assoc, batch_go]
  rw [key] at start
  obtain ⟨u₁, u₂, ⟨U, ρ, q'⟩, h₁, hit, h₂, br⟩ := marked start matched rfl fl
  have one : ∀ j ∈ dest.out.dom, j = t := by
    change ∀ j ∈ (FMap.empty.insert t _).dom, j = t
    simp
  obtain ⟨eq, split⟩ := joined_scene br empty one (FMap.val_insert_self ..)
  subst q'
  exact ⟨u₁, u₂, U, ρ, h₁, hit, h₂, split⟩

end
end SSA.LoopConversion.SilentTransfer.Proofs.Multiple
