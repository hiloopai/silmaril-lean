module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Batch

/-! Split off a long enough batch to preserve the first real mark.
Specializes Krishnaswami's loop prefix and two readings of a gate. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs.Multiple

open Nom SepAlg Machine Pool Designated.SC.Std Sys.MarkRank
open scoped ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Watch A Y} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {D s : Finset A} {σ : Scene A Y} {w : (thr A).Tr Y} {t : A} {p g : State A}
  {P : Post A X} {x : X} (c : Arrow s P (branch Y P))

abbrev beginAt (E : Watch A Y) (D : Finset A) (σ : Scene A Y) (t : A) (w : (thr A).Tr (Y ⊕ X))
    (p g : State A) (q : E.Q) : GState E X :=
  (D, Cfg.one σ.toTbl t w p (σ.tok.val t), ((σ.sansD16 t, g, q), false))

variable (sub : s ⊆ D) (ht : σ.pool.val t = some (w, p))
  (kn : Known E D σ q) (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
  (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g)

include sub ht kn side

theorem start_gate :
    Start (gate E c.run) D σ.toTbl t p (σ.tok.val t) ((σ.sansD16 t, g, q), false) := by
  obtain ⟨id, _, hp⟩ := Cfg.supports_thr kn.pool ht
  have other := Cfg.supports_withTbl (Cfg.supports_dropTok (Cfg.supports_dropThr kn.pool id) id) Tbl.supports_nil
  have gs := Cfg.supports_prod other (supports_iff_supp.mpr (kn.env.supp_part (Finset.Subset.refl _) kn.state)) side
  have en := kn.env.resume Heap.w1 pers mt_equivariant mt_noInvent (thr A).sem_smul
    c.sup.resume sub (F := fun _ => False) (fun _ _ _ h => h)
  exact ⟨en.gate (fun _ _ _ h => h), id, (Cfg.supports_iff.mp kn.pool).1, hp,
    fun _ h => (Cfg.supports_tok kn.pool h).2, fun π fix =>
      Prod.ext (supports_pair other (supports_pair gs kn.state) π fix) rfl⟩

include gd

theorem ready (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X)) (m : (x, p) ∈ P D)
    (yes : (system E).Inf (D, σ.setThr t (c.loop.run x) p, q)) :
    ∃ N, ∀ n ≥ N, (system (gate E c.run)).Inf (beginAt E D σ t ((batches c n).run x) p g q) := by
  obtain ⟨u, v, hr, mark, tail⟩ := yes.unfold
  have good := gd.setThr ht (c.loop.safe D x p sub hx m) subset_rfl (stopOk_empty _)
  let F := fun _ : E.Q => False
  have fr := split_frel_of (I := Sound (model A).Mt (thr A).sem E) (d := Tree.go c.run)
    ht gd.fits side (Cfg.ids_of_supportsD16 kn.pool) (Tree.ret (Sum.inr x))
    (by rw [Tree.go_inr]; exact GoodRev.sound good)
  rw [Tree.go_inr] at fr
  have st := start_gate c sub ht kn side
  have en := kn.env.resume Heap.w1 pers mt_equivariant mt_noInvent (thr A).sem_smul
    c.sup.resume sub (F := F) (fun _ _ _ h => h)
  have start : Start _ _ _ _ _ _ (σ.sansD16 t, g, q) :=
    ⟨en, st.id, st.tbl, st.part, st.tok, fun π fix => congrArg Prod.fst (st.state π fix)⟩
  have val := validRuns_dagger_lift Heap.w1 pers mt_equivariant mt_noInvent (thr A).sem_smul
    (c := c.run) (c.loop.valid sub hx m)
  have init := val.valid Heap.w1 (Finset.Subset.refl D) start (stopOk_empty _) (split_fitsD16 ht gd.fits side _)
  have paths := loop_prefix_runs Heap.w1 (σ₁ := Cfg.one σ.toTbl t (Tree.ret (Sum.inr x)) p (σ.tok.val t))
    (x := (σ.sansD16 t, g, q)) (FMap.val_single_self ..) fr F (by rw [Cfg.setThr_oneD16]; exact init) false hr
  simp only [Cfg.setThr_oneD16] at paths
  obtain ⟨N, hn⟩ := paths
  refine ⟨N, ?_⟩
  intro n large
  obtain ⟨D₁, τ, y, flag, pre, rel⟩ := hn n large
  obtain ⟨bit, ⟨U, ρ, z⟩, edge, real, rel'⟩ := (resume_split_sound Heap.w1).move _ _ _ _ rel mark
  obtain rfl : bit = true := real rfl
  have hit := gate_m (M := (model A).Mt) (sem := (thr A).sem) (d := Tree.go c.run)
    (F := F) (ok := fun _ => False) flag edge
  rw [Bool.or_true] at hit
  have inf : (system (E.resume (model A).Mt (thr A).sem (Tree.go c.run) F)).Inf (U, ρ, z) :=
    inf_resume_iff.mpr (Sys3.inf_apart_false_iff.mpr ((resume_split_sound Heap.w1).inf rel' tail))
  exact Sys.Inf.of_reach pre (Sys.Inf.of_move hit ((gate_open _).inf rfl inf))

omit sub ht kn side gd [Nominal A X] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
theorem unflag {d : Y ⊕ X → (thr A).Tr Y} {v : GState E X} {u : Finset A × Scene A Y × E.Q}
    (br : BRel (thr A).sem E d (v.1, v.2.1, v.2.2.1) u)
    (yes : (system ((E.resume (model A).Mt (thr A).sem d fun _ => False).gate fun _ => False)).Inf v) :
    (system E).Inf u :=
  (resume_merge Heap.w1 pers).inf br
    (Sys3.inf_apart_false_iff.mp (inf_resume_iff.mp ((gate_sim _).inf rfl yes)))

omit sub ht kn side gd [Nominal A X] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
theorem marked {b : X → (thr A).Tr (Y ⊕ X)} {v w : GState E X} {u : Finset A × Scene A Y × E.Q}
    (br : BRel (thr A).sem E (Tree.go b) (v.1, v.2.1, v.2.2.1) u)
    (path : (system (gate E b)).Reach v w) (off : v.2.2.2 = false) (on : w.2.2.2 = true) :
    ∃ x y z, (system E).Reach u x ∧ (system E).move x true y ∧ (system E).Reach y z ∧
      BRel (thr A).sem E (Tree.go b) (w.1, w.2.1, w.2.2.1) z := by
  obtain ⟨a, t, before, hit, after⟩ := gate_marked path off on
  have merge := resume_merge Heap.w1 pers (sem := (thr A).sem) (E := E) (d := Tree.go b)
  obtain ⟨x, h₁, r₁⟩ := merge.reach br (reach_resume_iff.mp before)
  have m : (W3r (model A).Mt (thr A).sem E (Tree.go b)).m a true t := by
    rw [sys_resume] at hit
    exact hit.resolve_left (fun h => h.2 rfl)
  obtain ⟨bit, y, mv, eq, r₂⟩ := merge.move _ _ _ _ r₁ m
  obtain rfl : bit = true := eq rfl
  obtain ⟨z, h₂, r₃⟩ := merge.reach r₂ (reach_resume_iff.mp after)
  exact ⟨x, y, z, h₁, mv, h₂, r₃⟩

end
end SSA.LoopConversion.SilentTransfer.Proofs.Multiple
