module

public import Silmaril.SSA.Refinement.IntermediateFault.Defs

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.11
at `1df3cb17934d33043540b19d20eeca6dc938c1b3`. See `NOTICES/KrishnaswamiSSA`.
Silmaril's concrete instance of the third-thread obstruction to deriving
soundness of the intermediate pool from the validity of two replacements.
-/

public section
noncomputable section

namespace SSA.Refinement.IntermediateFault

open Nom SepAlg Pool
open scoped ProdAlg Pointwise

attribute [local instance] tokens parts

variable {w w' : World} {D B : Finset ℕ} {p : Resource} {c : Program} {k : Op}
  {Post : Finset ℕ → Set (PUnit × Resource)} {Sp : Finset ℕ → Set Resource}

namespace Proofs

open Machine.DetCounter (supp_out supp_tok smul_res mk_snd join_held)

theorem equivariant : machine.Equivariant := by
  rintro π ⟨k, u⟩ w
  have eq : (fun o : Res ℕ (PUnit × World) => π • o) = id := funext (smul_res π)
  change machine.step ⟨k, u⟩ w = (machine.step ⟨k, u⟩ w).map fun O => (π • ·) '' O
  rw [eq]
  cases machine.step ⟨k, u⟩ w <;> simp

theorem noInvent : machine.NoInvent := fun _ _ _ _ o _ =>
  (Machine.DetCounter.supp_res o).symm ▸ Finset.empty_subset _

theorem progress (a : sig.Act) (w : World) : machine.step a w ≠ some ∅ := by
  obtain ⟨k, u⟩ := a
  cases k with
  | skip => exact fun h => Set.singleton_ne_empty _ (Option.some.inj h)
  | spend =>
    cases w with
    | absent => exact Ne.symm (Option.some_ne_none _)
    | held =>
      intro e
      have hm : Res.mk ∅ (PUnit.unit, Machine.DetCounter.Tok.held) ∈
          {o : Res ℕ (PUnit × World) | ∃ w', o = Res.mk ∅ (.unit, w')} := ⟨_, rfl⟩
      rw [Option.some.inj e] at hm
      exact hm

theorem act_iff (k : Op) :
    machine.ActStep ⟨k, .unit⟩ w B .unit w' ↔
      B = ∅ ∧ (k = .spend ∧ w = .held ∨ k = .skip ∧ w' = w) := by
  constructor
  · rintro ⟨O, he, ho, hb, _⟩
    have hz : B = ∅ := Finset.subset_empty.mp (by rwa [supp_out] at hb)
    cases k with
    | spend =>
      cases w with
      | absent => cases he
      | held => exact ⟨hz, .inl ⟨rfl, rfl⟩⟩
    | skip =>
      cases Option.some.inj he
      exact ⟨hz, .inr ⟨rfl, mk_snd (Set.mem_singleton_iff.mp ho)⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨_, rfl, ⟨_, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    · exact ⟨_, rfl, Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

private theorem held_of_defined (h : machine.step ⟨.spend, .unit⟩ w ≠ none) : w = .held := by
  cases w
  · exact (h rfl).elim
  · rfl

theorem localAct (a : sig.Act) : machine.LocalAct a := by
  obtain ⟨k, ⟨⟩⟩ := a
  constructor
  · intro h g w defd hj
    cases k with
    | skip => exact Option.some_ne_none _
    | spend =>
      obtain rfl := held_of_defined defd
      obtain ⟨_, rfl⟩ := join_held hj
      exact Option.some_ne_none _
  · intro h g w O B b w' defd hj he ho hb _ hd
    rcases (act_iff k).mp ⟨O, he, ho, hb, hd⟩ with ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · obtain rfl := held_of_defined defd
      obtain ⟨rfl, _⟩ := join_held hj
      exact ⟨w', join_emp _⟩
    · exact ⟨h, hj⟩
  · intro h g w O B b w' h' g₂ w₂ defd hj he ho hb _ hd hj' hj₂ _
    rcases (act_iff k).mp ⟨O, he, ho, hb, hd⟩ with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, rfl⟩⟩
    · obtain rfl := held_of_defined defd
      obtain ⟨rfl, rfl⟩ := join_held hj₂
      exact ⟨h', _, join_emp _, rfl, _, rfl⟩
    · obtain rfl := join_cancel hj hj'
      exact ⟨w₂, _, hj₂, rfl, Set.mem_singleton _⟩

theorem sem_equivariant (π : FinPerm ℕ) (φ : PUnit) (r : Resource) (h : r ∈ sem φ) :
    π • r ∈ sem (π • φ) := by
  have hs : supp (𝔸 := ℕ) r = ∅ := by
    rcases h with rfl | rfl <;> simp [owned, supp_emp, supp_prod, supp_tok]
  rw [smul_eq_of_fixes_supp (x := r) (by simp [hs])]
  exact h

theorem child_safe (h : p ∈ sem .unit) :
    machine.SafeDRev sem Post (fun _ => sem .unit) D child p :=
  Machine.safeD_stopRev (Tree.supports_node_const (fun _ _ => rfl) fun π _ => Tree.smul_bot π) h

theorem done_safe : machine.SafeDRev sem (fun _ => Set.univ) Sp D done p :=
  Machine.safeD_retRev (fun π _ => Tree.smul_ret π PUnit.unit) (Set.mem_univ _)

theorem spend_safe (hs : Supports (↑D : Set ℕ) c)
    (cont : ∀ w, machine.SafeDRev sem Post Sp D c (w, emp)) :
    machine.SafeDRev sem Post Sp D (call .spend c) owned := by
  apply Machine.safeD_baseRev (Tree.supports_node_const (fun _ _ => rfl) hs)
  intro g w hj
  obtain ⟨rfl, rfl⟩ := join_held hj
  refine ⟨Option.some_ne_none _, fun _ b w' _ _ => ⟨w', join_emp _, ?_⟩⟩
  simpa [supp_out, supp_tok, owned] using cont w'

theorem replacement_safe :
    machine.SafeDRev sem Post (fun _ => sem .unit) D (call .spend child) owned := by
  apply spend_safe (Tree.supports_node_const (fun _ _ => rfl) fun π _ => Tree.smul_bot π)
  intro w
  apply child_safe
  cases w
  · exact .inr rfl
  · exact .inl rfl

theorem skip_safe : SafeRetRev machine sem D (call .skip done) p := by
  apply Machine.safeD_baseRev (Tree.supports_node_const (fun _ _ => rfl)
    (fun π _ => Tree.smul_ret π PUnit.unit))
  intro g w hj
  refine ⟨Option.some_ne_none _, fun _ _ _ act _ => ?_⟩
  obtain ⟨_, ⟨bad, _⟩ | ⟨_, rfl⟩⟩ := (act_iff .skip).mp act
  · cases bad
  · exact ⟨p.1, hj, done_safe⟩

theorem live : original.pool.dom = names ∧ original.out.dom = ∅ := by
  constructor
  · simp [original, names, Cfg.setThr, Cfg.setTok, Cfg.withTbl, Cfg.closed, Finset.insert_comm]
    decide
  · rfl

theorem entries : original.pool.val 0 = some (receiver, handle) ∧
    original.pool.val 1 = some (child, owned) ∧ original.pool.val 2 = some (done, emp) := by
  simp [original, Cfg.setThr, Cfg.setTok, Cfg.withTbl, Cfg.closed]

theorem token : original.tok.val 1 = some .unit := by
  simp [original, Cfg.setThr, Cfg.setTok]

theorem running : original.th.val 1 = some (.unit, .running) := by
  simp [original, Cfg.setThr, Cfg.setTok, Cfg.withTbl, Tbl.thIns]

theorem permits : StopOk sem (fun _ => sem .unit) (original.tok.val 1) ∧
    StopOk sem (fun _ => ∅) (original.tok.val 2) := by
  simp [original, Cfg.setThr, Cfg.setTok, Cfg.withTbl, Cfg.closed, StopOk]

theorem known : Known idle names original .unit := by
  have hr : Supports (↑names : Set ℕ) receiver := by
    apply Tree.supports_node_const
    · intro π hπ
      change (⟨.inr .join, π 1⟩ : (thrSigF ℕ PUnit sig).Act) = _
      rw [hπ 1 (by simp [names])]
    · exact Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_ret π PUnit.unit)
  have hh : Supports (↑names : Set ℕ) handle := by
    intro π hπ
    rw [handle, smul_hdl, hπ 1 (by simp [names])]
  have init : Start idle names Tbl.nil 1 owned none .unit :=
    start_still (by simp [supp_emp]) (by simp [names]) (by simp [owned, supp_prod, supp_emp, supp_tok])
  have h : Supports (↑names : Set ℕ) (Cfg.closed 1 child owned) :=
    (init.known (child_safe (Post := fun _ => ∅) (.inl rfl)).supports).pool
  have h1 : 1 ∈ (↑names : Set ℕ) := by simp [names]
  refine ⟨init.env, ?_, init.state⟩
  unfold original
  refine Cfg.supports_setThr ?_ (by simp [names]) (fun π _ => Tree.smul_ret π PUnit.unit)
    (fun π _ => smul_eq_of_fixes_supp (by simp [supp_emp]))
  refine Cfg.supports_setThr ?_ (by simp [names]) hr hh
  exact Cfg.supports_setTok (Cfg.supports_withTbl h
    (Tbl.supports_thIns (Cfg.supports_tbl h) h1 (fun _ _ => rfl))) h1 (fun _ _ => rfl)

theorem fits : Fits sem original emp := by
  let σ := Cfg.closed 1 child owned
  have start : FitsAt sem σ emp owned := fitsAt_closed (join_emp _)
  let z : Resource := (.held, handle.2.1, emp, (runTok World 1 PUnit.unit).2.2.2)
  refine ⟨z, ?_, start.agree.thIns 1 .unit, start.good.thIns 1 (.unit, .running) (by simp), ?_⟩
  · unfold original
    rw [Cfg.slots_setThr, Cfg.part_setThr, Cfg.slots_setThr, Cfg.part_setThr,
      Cfg.slots_setTok, Cfg.part_setTok, Cfg.slots_thIns, Cfg.part_thIns]
    let y : Resource := (.held, (runTok World 1 PUnit.unit).2)
    have j₁ : Join (runTok World 1 PUnit.unit) owned y := ⟨join_comm (join_emp _), join_emp _⟩
    have j₂ : Join handle y z :=
      ⟨join_comm (join_emp _), join_emp _, join_comm (join_emp _), join_comm (join_emp _)⟩
    refine BigJoin.put ?_ ?_ (join_comm (join_emp _))
    · simp [Cfg.closed]
    refine BigJoin.put ?_ ?_ j₂
    · simp [Cfg.closed]
    refine BigJoin.put ?_ ?_ j₁
    · simp [Cfg.closed]
    refine BigJoin.put ?_ start.prod (join_comm (join_emp _))
    · simp [Cfg.closed]
  · rw [live.2]
    exact Finset.disjoint_empty_right _

end Proofs

end SSA.Refinement.IntermediateFault
