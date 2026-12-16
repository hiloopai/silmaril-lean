module

public import Silmaril.SSA.Refinement.LocalOutcomes.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, refinement §4.11 (T).
The slot calculation follows his `can_base` in PoolClosed. -/

public section

universe u

namespace SSA.Pool.LocalOutcomes.Proofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {p g z : Part 𝔸 W Fml}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

variable {a : S.Act} {h w : W}

theorem not_actionFault_iff :
    ¬ ActionFault M D a h ↔ ∀ g w, Join h g w → M.step a w ≠ none ∧
      ∀ B b v, M.ActStep a w B b v → Disjoint B D → ∃ h', Join h' g v := by
  constructor
  · intro nf g w j
    refine ⟨fun bad => nf ⟨g, w, j, .inl bad⟩, fun B b v st dis => ?_⟩
    by_contra hn
    exact nf ⟨g, w, j, .inr ⟨B, b, v, st, dis, hn⟩⟩
  · rintro ok ⟨g, w, j, bad | ⟨B, b, v, st, dis, hn⟩⟩
    · exact (ok g w j).1 bad
    · exact hn ((ok g w j).2 B b v st dis)

theorem actionFault_iff_of_pers [∀ k, Nominal 𝔸 (S.Arg k)]
    (hp : M.PersAct a) (ha : supp a ⊆ D) : ActionFault M D a h ↔ M.step a h = none := by
  refine ⟨fun bad => ?_, fun e => ⟨emp, h, join_emp h, .inl e⟩⟩
  by_contra hn
  apply not_actionFault_iff.mpr _ bad
  intro g w j
  refine ⟨hp.safe hn j, ?_⟩
  rintro B b v ⟨O, he, mem, sub, dis⟩ fr
  exact hp.frame hn j he mem sub (fr.mono_right ha) dis

theorem fresh_outcome {O : Set (Res 𝔸 (S.Ret a.kind × W))} (he : M.step a w = some O)
    (o : Res 𝔸 (S.Ret a.kind × W)) (E : Finset 𝔸) :
    o ∈ O ↔ ∃ B b v, M.ActStep a w B b v ∧ Disjoint B E ∧ Res.mk B (b, v) = o := by
  constructor
  · intro ho
    obtain ⟨B, ⟨b, v⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (E ∪ supp w)
    have hx := Res.mk_inter_supp B (b, v)
    have dis := hd.mono_left (Finset.inter_subset_left (s₂ := supp (b, v)))
    exact ⟨_, b, v, ⟨O, he, hx.symm ▸ ho, Finset.inter_subset_right,
      dis.mono_right Finset.subset_union_right⟩, dis.mono_right Finset.subset_union_left, hx⟩
  · rintro ⟨B, b, v, ⟨O', he', ho, _⟩, _, rfl⟩
    exact Option.some.inj (he'.symm.trans he) ▸ ho

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem rest (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) :
    ∃ e, BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ Join p e z := by
  obtain ⟨e, he, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  exact ⟨e, he, hj⟩

variable {k : S.Kind} {v : S.Arg k}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {B N : Finset 𝔸} {b : S.Ret k} {w' : W} {σ' : Cfg 𝔸 S W Fml X}

theorem base_step_iff (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    {e : Part 𝔸 W Fml} (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) :
    Step M sem σ g t B N σ' ↔ ∃ b w' h', M.ActStep ⟨k, v⟩ z.1 B b w' ∧ Join h' e.1 w' ∧
      N = supp z.1 ∪ supp (b, w') ∧ σ' = σ.setThr t (κ b) (h', p.2) := by
  have j := hf.thr_join ht he
  constructor
  · intro st
    obtain ⟨e', z', b, w', h', he', j', act, post, rfl, rfl⟩ := st.base_inv ht
    obtain rfl := he.func he'
    obtain rfl := join_func j j'
    exact ⟨b, w', h', act, post, rfl, rfl⟩
  · rintro ⟨b, w', h', act, post, rfl, rfl⟩
    exact Step.base ht he j act post

theorem base_step (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (nf : ¬ ActionFault M D ⟨k, v⟩ p.1) (st : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h', Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) := by
  obtain ⟨e, he, j⟩ := rest hf ht
  obtain ⟨h', post⟩ := (not_actionFault_iff.mp nf e.1 z.1 j.1).2 B b w' st hd
  exact ⟨h', Step.base ht he j st post, (fitsAt_base hf ht he j post _).2⟩

theorem base_outcomes (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (nf : ¬ ActionFault M D ⟨k, v⟩ p.1) (E : Finset 𝔸) :
    ∃ O, M.step ⟨k, v⟩ z.1 = some O ∧ ∀ o, o ∈ O ↔ ∃ B b w' h',
      Disjoint B (D ∪ E) ∧ Res.mk B (b, w') = o ∧ M.ActStep ⟨k, v⟩ z.1 B b w' ∧
      Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) := by
  obtain ⟨e, _, j⟩ := rest hf ht
  obtain ⟨O, he⟩ := Option.ne_none_iff_exists'.mp (not_actionFault_iff.mp nf e.1 z.1 j.1).1
  refine ⟨O, he, fun o => ?_⟩
  rw [fresh_outcome he o (D ∪ E)]
  constructor
  · rintro ⟨B, b, w', st, dis, eq⟩
    obtain ⟨h', step, fits⟩ := base_step hf ht nf st (dis.mono_right Finset.subset_union_left)
    exact ⟨B, b, w', h', dis, eq, st, step, fits⟩
  · rintro ⟨B, b, w', _, dis, eq, st, _⟩
    exact ⟨B, b, w', st, dis, eq⟩

theorem base_eStep {Q : Type u} {part : Q → Part 𝔸 W Fml} {q : Q}
    (hf : FitsAt sem σ (part q) z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (nf : ¬ ActionFault M D ⟨k, v⟩ p.1) (st : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h', EStep M sem part (D, σ, q)
      (D ∪ supp z.1 ∪ supp (b, w'), σ.setThr t (κ b) (h', p.2), q) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) (part q) (w', z.2) := by
  obtain ⟨h', step, fits⟩ := base_step hf ht nf st hd
  obtain ⟨_, _, _, _, hw⟩ := st
  refine ⟨h', ?_, fits⟩
  have mv := EStep.mk hf step (Finset.disjoint_union_right.mpr ⟨hd, hw⟩)
  rwa [Finset.union_eq_left.mpr (Finset.subset_union_left.trans Finset.subset_union_right),
    ← Finset.union_assoc] at mv

end SSA.Pool.LocalOutcomes.Proofs
