module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Examples.Defs
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeCut.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.4, 4.6,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Silmaril countermodels for the role of I0. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.Refinement.ClosedOutcomes.Examples

open Nom SepAlg Pool
open scoped ProdAlg Pointwise
open Observations.Examples (World sem)

attribute [local instance] tokens parts

namespace Proofs

variable {w w' : World} {B D : Finset ℕ} {b : Reply}

private theorem supp_out (p : Reply × World) : supp (𝔸 := ℕ) p = ∅ := by
  apply Finset.subset_empty.mp
  apply supp_subset
  intro π _
  obtain ⟨u | u, w⟩ := p <;> rfl

theorem equivariant : machine.Equivariant := by
  rintro π ⟨k, u⟩ w
  cases k
  · exact congrArg some (Set.image_empty _).symm
  · have hx (b : Reply) : π • (Res.mk ∅ (b, w) : Res ℕ _) = Res.mk ∅ (b, w) :=
      smul_eq_of_fixes_supp (by simp [Res.supp_mk, supp_out])
    apply congrArg some
    ext o
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨_, ⟨b, rfl⟩, hx b⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, hx b⟩

theorem noInvent : machine.NoInvent := by
  rintro ⟨k, u⟩ w _ h o ho
  cases k
  · cases Option.some.inj h
    exact ho.elim
  · cases Option.some.inj h
    obtain ⟨b, rfl⟩ := ho
    simp [Res.supp_mk, supp_out]

theorem choose_iff : machine.ActStep choose w B b w' ↔ B = ∅ ∧ w' = w := by
  constructor
  · rintro ⟨O, he, ho, sub, _⟩
    have hz : B = ∅ := Finset.subset_empty.mp (by rwa [supp_out] at sub)
    cases Option.some.inj he
    obtain ⟨v, eq⟩ := ho
    obtain ⟨π, h, _⟩ := Res.exists_perm_of_mk_eq eq ∅ (by simp) (by simp)
    exact ⟨hz, congrArg Prod.snd h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, rfl, ⟨_, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

theorem wait_no : ¬ machine.ActStep wait w B b w' := by
  rintro ⟨_, he, ho, _⟩
  cases Option.some.inj he
  exact ho

theorem sup_zero : Supports (↑D : Set ℕ) zero := fun π _ => by rw [zero, Tree.smul_ret]; rfl

theorem sup_blocked : Supports (↑D : Set ℕ) blocked :=
  Tree.supports_node_const (fun _ _ => rfl) sup_zero

theorem sup_branch : Supports (↑D : Set ℕ) branch := by
  intro π hπ
  rw [branch, Tree.smul_node]
  congr 1
  funext b
  cases b with
  | inl u => exact sup_blocked π hπ
  | inr u => exact sup_zero π hπ

private inductive Shape : ℕ → Plain → Prop
  | start : Shape 1 branch
  | stuck : Shape 0 blocked
  | done : Shape 0 zero

private theorem advance {n : ℕ} {c d : Plain} (hc : Shape n c) (hs : machine.Step c w B d w') :
    B = ∅ ∧ w' = w ∧ 0 < n ∧ Shape 0 d := by
  cases hc with
  | start =>
    obtain ⟨b, act, _, rfl⟩ := Machine.step_node_iff.mp hs
    obtain ⟨rfl, rfl⟩ := choose_iff.mp act
    refine ⟨rfl, rfl, Nat.zero_lt_one, ?_⟩
    cases b with
    | inl _ => exact .stuck
    | inr _ => exact .done
  | stuck => exact (wait_no (Machine.step_node_iff.mp hs).choose_spec.1).elim
  | done => exact (machine.not_step_ret hs).elim

variable {E : SSA.Env ℕ World} {q q' : E.Q} {h h' : World} {c : Plain} {x : Val ℕ} {N : Finset ℕ}

private theorem erase_exits (he : machine.AExits E D c h q B N x h' q') {n : ℕ} (hc : Shape n c) :
    machine.AExits E D zero h q B N x h' q' := by
  induction he generalizing n with
  | ret =>
    generalize heq : Tree.ret _ = d at hc
    cases hc with
    | start => exact (Tree.ret_ne_node _ _ _ heq).elim
    | stuck => exact (Tree.ret_ne_node _ _ _ heq).elim
    | done => rw [← heq]; exact .ret ..
  | step hj hs hj' hd hr ih =>
    obtain ⟨rfl, rfl, _, next⟩ := advance hc hs
    obtain rfl := join_cancel hj hj'
    simpa using ih next
  | move hm hj hd hd' hr ih => exact .move hm hj hd hd' (ih hc)

private inductive Erase (E : SSA.Env ℕ World) :
    ℕ → (Finset ℕ × Plain × World × E.Q) → (Finset ℕ × Plain × World × E.Q) → Prop
  | mk {n D c h q} : Shape n c → Erase E n (D, c, h, q) (D, zero, h, q)

private theorem erase_sim : (machine.asys E).ISim (machine.asys E) (Erase E) := by
  constructor
  · rintro _ _ _ ⟨D', d, h', q'⟩ ⟨hc⟩ ⟨_, B, _, hj, hs, hj', _, eqD, eqq⟩
    dsimp at eqD eqq hj hj' hs
    subst D' q'
    obtain ⟨rfl, rfl, lt, next⟩ := advance hc hs
    obtain rfl := join_cancel hj hj'
    rw [Finset.union_empty]
    exact .inr ⟨0, lt, .mk next⟩
  · rintro n _ _ b ⟨D', d, h', q'⟩ ⟨hc⟩ ⟨N, w, hm, hj, hd, hd', eqD, eqd, eqh⟩
    dsimp at eqD eqd eqh
    subst D' d h'
    exact ⟨n, b, (_, zero, _, q'), ⟨N, w, hm, hj, hd, hd', rfl, rfl, rfl⟩, id, .mk hc⟩
  · rintro _ _ _ ⟨hc⟩ he
    cases hc with
    | start => exact (Tree.bot_ne_node _ _ he.symm).elim
    | stuck => exact (Tree.bot_ne_node _ _ he.symm).elim
    | done => exact (Tree.bot_ne_ret _ he.symm).elim

private theorem right_step : machine.Step branch w ∅ zero w :=
  Machine.step_node_iff.mpr ⟨.inr .unit, choose_iff.mpr ⟨rfl, rfl⟩,
    ⟨∅, sup_branch, Finset.disjoint_empty_left _⟩, rfl⟩

private theorem right_reach (fit : E.Fits h q) :
    (machine.asys E).Reach (D, branch, h, q) (D, zero, h, q) := by
  obtain ⟨w, hj⟩ := fit
  apply Sys.Reach.step
  exact ⟨w, ∅, w, hj, right_step, hj, Finset.disjoint_empty_left _, (Finset.union_empty _).symm, rfl⟩

theorem agree (h : World) : machine.AgreeAlong branch zero h := by
  constructor
  · intro E D q fit N q' r
    constructor
    · rintro ⟨B, x, h', he, eq⟩
      exact ⟨B, x, h', erase_exits he .start, eq⟩
    · rintro ⟨B, x, h', he, eq⟩
      obtain ⟨w, hj⟩ := fit
      refine ⟨B, x, h', ?_, eq⟩
      rw [← Finset.empty_union B]
      exact .step hj right_step hj (Finset.disjoint_empty_left _) (by simpa using he)
  · intro E D q fit q'
    constructor
    · rintro ⟨_, _, _, hr⟩
      obtain ⟨_, _, hr', ⟨_⟩⟩ := erase_sim.reach (.mk .start) hr
      exact ⟨_, _, _, hr'⟩
    · rintro ⟨_, _, _, hr⟩
      exact ⟨_, _, _, (right_reach fit).trans hr⟩
  · intro E D q fit q'
    constructor
    · rintro ⟨_, _, _, hr, hd⟩
      obtain ⟨_, _, hr', he⟩ := erase_sim.reach (.mk .start) hr
      have hd' := erase_sim.div he hd
      cases he
      exact ⟨_, _, _, hr', hd'⟩
    · rintro ⟨_, _, _, hr, hd⟩
      exact ⟨_, _, _, (right_reach fit).trans hr, hd⟩
  · intro E D q fit
    exact ⟨erase_sim.inf (.mk .start), fun h => Sys.Inf.of_reach (right_reach fit) h⟩

variable {p : Part ℕ World PUnit} {Post : Finset ℕ → Set (Val ℕ × Part ℕ World PUnit)}
  {Sp : Finset ℕ → Set (Part ℕ World PUnit)}

theorem safe_blocked : machine.SafeDRev sem Post Sp D blocked.thrF p := by
  have hs := Tree.thrF_supports (Fml := PUnit) (sup_blocked (D := D))
  rw [blocked, Tree.thrF_node] at hs ⊢
  exact Machine.safeD_baseRev hs fun _ _ _ =>
    ⟨Option.some_ne_none _, fun _ _ _ act _ => (wait_no act).elim⟩

private theorem return_zero (ok : (Val.num 0, p) ∈ Post D) :
    machine.SafeDRev sem Post Sp D zero.thrF p := by
  have hs := Tree.thrF_supports (Fml := PUnit) (sup_zero (D := D))
  rw [zero, Tree.thrF_ret] at hs ⊢
  exact Machine.safeD_retRev hs ok

private theorem return_branch (ok : ∀ K, (Val.num 0, p) ∈ Post K) :
    machine.SafeDRev sem Post Sp D branch.thrF p := by
  have hs := Tree.thrF_supports (Fml := PUnit) (sup_branch (D := D))
  rw [branch, Tree.thrF_node] at hs ⊢
  apply Machine.safeD_baseRev hs
  intro g w hj
  refine ⟨Option.some_ne_none _, ?_⟩
  intro B b w' act _
  obtain ⟨_, rfl⟩ := choose_iff.mp act
  refine ⟨p.1, hj, ?_⟩
  cases b with
  | inl _ => exact safe_blocked
  | inr _ => exact return_zero (ok _)

private theorem safe_branch : SafeRetRev machine sem D branch.thrF p :=
  return_branch (fun _ => Set.mem_univ _)

private theorem safe_zero : SafeRetRev machine sem D zero.thrF p :=
  return_zero (Set.mem_univ _)

theorem typed (D : Finset ℕ) :
    machine.TEqRev sem (fun _ => {(Val.num 0, emp)}) (fun _ => ∅) D branch.thrF zero.thrF emp :=
  Machine.TEqRev.thrF equivariant noInvent Machine.DetCounter.tok_w1 (by simp [supp_emp])
    sup_branch sup_zero (return_branch (fun _ => Set.mem_singleton _)) (return_zero (Set.mem_singleton _))
    ((agree _).agreeNom D)

theorem four (D : Finset ℕ) : EquivRev machine sem D branch.thrF zero.thrF emp :=
  EquivRev.of_agreeNom Machine.DetCounter.tok_w1 equivariant noInvent Observations.Examples.sem_equivariant
    (by simp [supp_emp]) sup_branch sup_zero safe_branch safe_zero ((agree _).agreeNom D)

theorem start {D : Finset ℕ} (hd : 0 ∈ D) : Start idle D Tbl.nil 0 emp none .unit :=
  start_still (by simp [supp_emp]) hd (by simp [supp_emp])

theorem fit (c : Program) : FitsAt sem (initial c) emp emp :=
  fitsAt_closed (join_emp (emp : Part ℕ World PUnit))

theorem related {c : Program} (hd : 0 ∈ D) (hs : SafeRetRev machine sem D c emp) :
    Related machine sem (fun _ => Set.univ) 0 emp D (St.init c.forget) .absent (initial c) :=
  Related.init Machine.DetCounter.tok_w1
    (Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hs)
    subset_rfl (start hd) (fit c)

theorem pick {σ : Config} {z : Part ℕ World PUnit} {κ : Reply → Program} {t : ℕ}
    (hf : FitsAt sem σ emp z) (ht : σ.pool.val t = some (Tree.node ⟨.inl true, .unit⟩ κ, p))
    (b : Reply) : GStep machine sem emp D σ ∅ D (σ.setThr t (κ b) p) := by
  obtain ⟨e, rest, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  have act := (choose_iff (w := z.1) (b := b)).mpr ⟨rfl, rfl⟩
  have hs := Step.base (sem := sem) ht rest hj act hj.1
  have hg := GStep.mk (D := D) hf hs (Finset.disjoint_empty_left _)
  simpa [supp_out, Machine.DetCounter.supp_tok] using hg

theorem dead (hd : 0 ∈ D) : StuckAt machine sem idle D (initial branch.thrF) .unit .unit := by
  have hr := related hd (safe_branch (D := D))
  have nf K ρ (h : (sys machine sem idle).Reach (D, initial branch.thrF, .unit) (K, ρ, .unit)) :=
    (hr.future (reach_still_iff.mp h).choose_spec).1.nofault
  apply (LocalOutcomes.stuckAt_iff ⟨_, fit _⟩ nf).mpr
  have hb : branch.thrF = Tree.node (⟨.inl true, .unit⟩ : (thrSigF ℕ PUnit sig).Act)
      (fun b => Tree.thrF (Sum.elim (fun _ => blocked) (fun _ => zero) b)) := Tree.thrF_node ..
  have ht : (initial branch.thrF).pool.val 0 = some (branch.thrF, emp) := FMap.val_single_self ..
  nth_rw 2 [hb] at ht
  have hs := pick (D := D) (fit _) ht (.inl .unit)
  have hset : (initial branch.thrF).setThr 0 blocked.thrF emp = initial blocked.thrF :=
    one_setThr Tbl.nil Tbl.nil 0 _ _ _ _ _ _
  change GStep machine sem emp D _ ∅ D ((initial branch.thrF).setThr 0 blocked.thrF emp) at hs
  rw [hset] at hs
  refine ⟨D, initial blocked.thrF, emp, reach_still_iff.mpr ⟨_, .single hs⟩,
    Finset.singleton_ne_empty _, fit _, ?_, ?_⟩
  · intro t c p ht
    obtain rfl : t = 0 := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some ht)
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_single_self ..).symm.trans ht))
    exact ⟨_, _, Tree.thrF_node wait _, rfl⟩
  · intro b v h
    cases h with | mk _ hm _ _ _ => exact hm

theorem zero_not_dead : ¬ StuckAt machine sem idle D (initial zero.thrF) .unit .unit := by
  rw [zero, Tree.thrF_ret]
  rw [initial, Cfg.closed_eq_one]
  apply not_stuckAt_ret
  exact ⟨_, fit (Tree.ret (.num 0))⟩

theorem not_le (s : Finset ℕ) : ¬ NoFault.LeS machine sem (fun _ => ∅) s branch.thrF zero.thrF emp := by
  intro h
  have hd := Finset.mem_insert_self 0 s
  exact zero_not_dead ((OpenLock.Correspondence.on_iff.mp h).2.2.2 idle (insert 0 s) .unit 0 Tbl.nil
    none (Finset.subset_insert ..) (start hd) (stopOk_empty none) ⟨_, fit _⟩ .unit (dead hd))

theorem segments (D : Finset ℕ) (h : World) :
    machine.AgreeNom D (Tree.cut (branch.thrF : Program)) (Tree.cut (zero.thrF : Program)) h := by
  rw [Tree.cut_thrF, Tree.cut_thrF]
  exact Machine.AgreeNom.bind equivariant noInvent Machine.DetCounter.tok_w1 sup_branch sup_zero
    (by simp [Machine.DetCounter.supp_tok]) (Tree.funSupports_ret_inl _) (Tree.funSupports_ret_inl _)
    ((agree h).agreeNom D) (fun _ _ _ => Machine.AgreeNom.refl ..)

private theorem zero_done : (St.init (Tree.forget (zero.thrF : Program))).Done (.num 0) := by
  have e := St.tree_init_main ⟨∅, Tree.forget_supports (Tree.thrF_supports (Fml := PUnit) sup_zero)⟩
  refine ⟨(Option.some.inj e).trans ?_, fun _ _ h => nomatch h⟩
  rw [zero, Tree.thrF_ret, Tree.forget_ret]

theorem common_exit :
    let o : Res ℕ (Val ℕ × World) := Res.mk ∅ (Val.num 0, .absent)
    .exit o ∈ observed machine (branch.thrF : Program) .absent ∧
      .exit o ∈ observed machine (zero.thrF : Program) .absent := by
  intro o
  have h : machine.withSched.ExitsTo (run (St.init (Tree.forget (zero.thrF : Program)))) .absent o := by
    rw [run_done zero_done]
    exact ⟨∅, _, _, .ret .., rfl⟩
  have he : supp (𝔸 := ℕ) (emp : Part ℕ World PUnit) ⊆ {0} := by simp [supp_emp]
  exact ⟨LeSRev.exitsTo_closed equivariant noInvent (four {0}).2 (fit zero.thrF)
    (Finset.mem_singleton_self 0) he he h, h⟩

theorem distinguishes :
    .deadlock ∈ observed machine (branch.thrF : Program) .absent ∧
      .deadlock ∉ observed machine (zero.thrF : Program) .absent := by
  have hd := Finset.mem_singleton_self 0
  refine ⟨(Related.blocked_iff equivariant (related hd safe_branch)).mpr (.inl (dead hd)), ?_⟩
  change ¬ machine.withSched.Blocked (run (St.init (Tree.forget (zero.thrF : Program)))) .absent
  rw [run_done zero_done]
  exact Machine.not_blocked_ret'

end Proofs
end SSA.Refinement.ClosedOutcomes.Examples
