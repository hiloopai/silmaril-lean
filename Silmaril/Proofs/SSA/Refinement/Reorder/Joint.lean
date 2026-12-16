module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
public import Silmaril.Proofs.SSA.Refinement.Reorder.Flow
import Silmaril.Proofs.SSA.Refinement.Reorder.Waits
import Silmaril.Proofs.SSA.Refinement.Reorder.Step
import Silmaril.Proofs.SSA.Refinement.Reorder.Stopped

/-! New joint-deadlock argument for Neel Krishnaswami's SC pool. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t a : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Y : Type u} {r : Y → Tree (thrSigF 𝔸 Fml S).R X} {x : Tree (thrSigF 𝔸 Fml S).R Y}
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q}
  {pp pp' pq ps : Part 𝔸 W Fml}
  (hw : NomSepAlg.W1 𝔸 W)

include hw

private theorem stopped_iff
    (h : FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ)
    (hx : Tree.ChildStops x) (nr : ∀ v, x ≠ Tree.ret v) (ha : a ∈ D)
    (serial : Ready M sem E t (D, σ, q)) (nf : Free M sem E (D, τ.stopThr a Q pq, q))
    (fit : Fits sem (τ.stopThr a Q pq) (E.part q)) :
    (sys M sem E).Dead (D, σ, q) ↔ (sys M sem E).Dead (D, τ.stopThr a Q pq, q) := by
  obtain ⟨z, hz⟩ := fit
  obtain ⟨_, _, hf, same, _⟩ := h.fits_stopped hz
  rw [LocalOutcomes.dead_iff hf (free_iff_no_lFault.mp serial.free _ (.refl _)),
    LocalOutcomes.dead_iff hz (free_iff_no_lFault.mp nf _ (.refl _)), same, waits_stopped h nr]
  apply and_congr_right
  intro _
  constructor
  · intro silent b v mv
    obtain ⟨_, _, _, move, _⟩ := (forward_sim hw serial.known.env.fresh).move _ _ _ _ _
      (Forward.stopped (Finset.Subset.refl D) ha h hx serial) mv
    exact silent _ _ move
  · intro silent b v mv
    obtain ⟨_, move⟩ := move_stopped h ⟨z, hz⟩ serial.known.env ha mv
    exact silent _ _ move

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  {n : ℕ}

include he hs

private theorem same_stuck {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (e : v.2 = u.2) (kn : Known E v.1 v.2.1 v.2.2)
    (live : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    StuckAt M sem E v.1 v.2.1 v.2.2 u.2.2 := by
  obtain ⟨U, σ, q⟩ := u
  obtain ⟨V, τ, q'⟩ := v
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨_, _, .refl _, live, dead_names hw he hs kn hd⟩

theorem forward_order (ready : Ready M sem E t (D, σ, q))
    (nf : Free M sem E (D, τ, q)) (fit : Fits sem τ (E.part q))
    (h : Forward M sem E t Q κs r n (D, τ, q) (D, σ, q)) :
    Observations.PoolOrder M sem {Observations.dead} E D τ σ q := by
  refine poolOrder_of_isim (forward_sim hw ready.known.env.fresh) (fun _ _ _ h => h.same) ?_ h
  rintro _ u v ru rv rel _ rfl live nb dis
  have dead : (sys M sem E).Dead u := ⟨nb, dis⟩
  have free := nf.reach ru
  obtain ⟨z, hz⟩ := fits_reach ru fit
  have waits := ((LocalOutcomes.dead_iff hz (free_iff_no_lFault.mp nf _ ru)).mp dead).1
  cases rel with
  | done _ eq => exact same_stuck hw he hs eq (ready.reach hw rv).known live dead
  | run _ _ pair _ _ => exact (LocalOutcomes.waits_node.mp (waits _ _ _ pair.thr_a)).elim
  | @stopped U V σ τ q a pp pp' pq ps x sub ha pair hx serial =>
    have parent := (FMap.val_erase_of_ne τ.pool pair.ne.symm).trans pair.thr_t
    have nr : ∀ v, x ≠ Tree.ret v := by
      intro y eq
      rw [eq, Tree.ret_bind] at parent
      obtain ⟨_, bad⟩ := LocalOutcomes.waits_node.mp (waits t _ _ parent)
      have clash := (FMap.val_insert_self τ.th a (Q, .stopped pq)).symm.trans bad
      cases (Prod.mk.inj (Option.some.inj clash)).2
    have hd := (stopped_iff hw pair hx nr ha (serial.more sub) free ⟨z, hz⟩).mpr dead
    exact ⟨V, σ, .refl _, Finset.nonempty_iff_ne_empty.mp ⟨_, FMap.mem_dom_of_eq_some pair.thr_s⟩,
      dead_names hw he hs serial.known hd⟩

theorem backward_order (serial : Ready M sem E t (D, σ, q)) (ready : Ready M sem E t (D, τ, q))
    (h : Backward M sem E t Q κs r n (D, σ, q) (D, τ, q)) :
    Observations.PoolOrder M sem {Observations.dead} E D σ τ q := by
  refine poolOrder_of_isim (backward_sim hw) (fun _ _ _ h => h.same) ?_ h
  rintro _ u v ru rv rel _ rfl live nb dis
  have dead : (sys M sem E).Dead u := ⟨nb, dis⟩
  cases rel with
  | done _ eq => exact same_stuck hw he hs eq (ready.reach hw rv).known live dead
  | @run U V σ τ q a pp pp' pq ps x sub ha pair hx both hpq kn fit =>
    obtain ⟨z, hz⟩ := fit
    by_cases ret : ∃ y, x = Tree.ret y
    · obtain ⟨y, rfl⟩ := ret
      obtain ⟨_, K, first, second, _⟩ := pair.mid_ret.finish (M := M) (E := E) (q := q) hz hpq V
      have run := (Sys.Reach.step first).trans (Sys.Reach.step second)
      exact ⟨K, σ, run, live, dead_names hw he hs (both.reach hw run).known dead⟩
    · have stop := Step.stop (M := M) (g := E.part q) pair.thr_a pair.fj.tok_a pair.fj.th_a hpq
      have path : (sys M sem E).Reach (V, τ, q) (V ∪ ∅ ∪ supp z.1, τ.stopThr a Q pq, q) :=
        Sys.Reach.step (EStep.mk (D := V) hz stop (Finset.disjoint_empty_left _))
      have endReady := both.reach hw path
      let K := U ∪ (V ∪ ∅ ∪ supp z.1)
      have parent : Ready M sem E t (K, σ, q) := (serial.reach hw ru).more Finset.subset_union_left
      have hd := (stopped_iff hw pair hx (fun y eq => ret ⟨y, eq⟩)
        (Finset.mem_union_left _ ha) parent (endReady.free.more Finset.subset_union_right)
        (stop.fits ⟨_, hz⟩)).mp (dead_names hw he hs parent.known dead)
      have ht := (FMap.val_erase_of_ne τ.pool pair.ne.symm).trans pair.thr_t
      exact ⟨_, _, path, Finset.nonempty_iff_ne_empty.mp ⟨_, FMap.mem_dom_of_eq_some ht⟩,
        dead_names hw he hs endReady.known hd⟩

end SSA.Refinement.Reorder.Proofs
