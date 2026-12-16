module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolFault.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem ThrFault.proof_mono (hD : D ⊆ D') (h : ThrFault M sem D' c p o) : ThrFault M sem D c p o := by
  cases h with
  | act hc hj hn => exact .act hc hj hn
  | frame hc hj hst hd hn =>
    exact .frame hc hj hst (Finset.disjoint_of_subset_right hD hd) hn
  | fork hc hn => exact .fork hc hn
  | stop hc hn => exact .stop hc hn
  | join hc hn => exact .join hc hn
  | detach hc hn => exact .detach hc hn
  | newlock hc hn => exact .newlock hc hn
  | acquire hc hn => exact .acquire hc hn
  | release hc hn => exact .release hc hn
  | destroy hc hn => exact .destroy hc hn

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Fault.proof_lfault (h : Fault M sem σ g) : LFault M sem D σ := by
  cases h with
  | base ht hz hnone =>
    obtain ⟨E, -, hpE⟩ := hz.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
    rw [Cfg.part_thr_of ht] at hpE
    exact ⟨_, _, _, ht, .act rfl hpE.1 hnone⟩
  | fork ht hn => exact ⟨_, _, _, ht, .fork rfl hn⟩
  | stop ht hn => exact ⟨_, _, _, ht, .stop rfl hn⟩
  | join ht hn => exact ⟨_, _, _, ht, .join rfl hn⟩
  | detach ht hn => exact ⟨_, _, _, ht, .detach rfl hn⟩
  | newlock ht hn => exact ⟨_, _, _, ht, .newlock rfl hn⟩
  | acquire ht hn => exact ⟨_, _, _, ht, .acquire rfl hn⟩
  | release ht hn => exact ⟨_, _, _, ht, .release rfl hn⟩
  | destroy ht hn => exact ⟨_, _, _, ht, .destroy rfl hn⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem ThrFault.proof_of_step_none {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : M.step ⟨k, v⟩ p.1 = none) : ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o :=
  .act rfl (join_emp p.1) h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_not_thrFault_step {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o) : M.step ⟨k, v⟩ p.1 ≠ none :=
  fun hn => h (.proof_of_step_none hn)

omit [Nominal 𝔸 X] in
theorem proof_not_thrFault_iff_step {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hM : M.PersAct ⟨k, v⟩) (hv : supp v ⊆ D) :
    ¬ ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o ↔ M.step ⟨k, v⟩ p.1 ≠ none := by
  refine ⟨proof_not_thrFault_step, fun hne hf => ?_⟩
  cases hf with
  | act hc hj hn =>
    cases Tree.node_act_inj hc
    exact hM.safe hne hj hn
  | frame hc hj hst hd hn =>
    cases Tree.node_act_inj hc
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hst
    obtain ⟨h', hj'⟩ := hM.frame hne hj hO hmem hBsub
      (by rw [ActSig.supp_act]; exact Finset.disjoint_of_subset_right hv hd) hBw
    exact hn h' hj'
  | fork hc _ => cases Tree.node_act_inj hc
  | stop hc _ => cases Tree.node_act_inj hc
  | join hc _ => cases Tree.node_act_inj hc
  | detach hc _ => cases Tree.node_act_inj hc
  | newlock hc _ => cases Tree.node_act_inj hc
  | acquire hc _ => cases Tree.node_act_inj hc
  | release hc _ => cases Tree.node_act_inj hc
  | destroy hc _ => cases Tree.node_act_inj hc

theorem _root_.SSA.Machine.SafeDRev.proof_not_thrFault {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hs : M.SafeDRev sem Q Sp D c p)
    (ho : ∀ p' ∈ Sp D, ∃ Qf, o = some Qf ∧ p' ∈ sem Qf) : ¬ ThrFault M sem D c p o := by
  intro hf
  cases hf with
  | act hc hj hn => exact (hs.unfold.base _ _ _ hc _ _ hj).1 hn
  | frame hc hj hst hd hn =>
    obtain ⟨h', hj', -⟩ := (hs.unfold.base _ _ _ hc _ _ hj).2 _ _ _ hst hd
    exact hn h' hj'
  | fork hc hn =>
    obtain ⟨hP, pc, pp, hpc, hj, -⟩ := hs.unfold.fork _ _ _ hc
    exact hn ⟨hP, pc, pp, hpc, hj⟩
  | stop hc hn =>
    obtain ⟨Qf, hQ, hp⟩ := ho p (hs.unfold.stop _ hc)
    exact hn Qf hQ hp
  | join hc hn =>
    obtain ⟨Qf, p₀, hj, -⟩ := hs.unfold.join _ _ hc
    exact hn ⟨Qf, p₀, hj⟩
  | detach hc hn =>
    obtain ⟨Qf, p₀, hj, he, -⟩ := hs.unfold.detach _ _ hc
    exact hn ⟨Qf, p₀, hj, he⟩
  | newlock hc hn =>
    obtain ⟨hP, pR, p₀, hm, hj, -⟩ := hs.unfold.newlock _ _ hc
    exact hn ⟨hP, pR, p₀, hm, hj⟩
  | acquire hc hn =>
    obtain ⟨cl, p₀, hh, hj, -⟩ := hs.unfold.acquire _ _ hc
    exact hn ⟨cl, p₀, hh, hj⟩
  | release hc hn =>
    obtain ⟨cl, p₀, pR, p₁, hh, -, hj, hm, hj', -⟩ := hs.unfold.release _ _ hc
    exact hn ⟨cl, p₀, pR, p₁, hh, hj, hm, hj'⟩
  | destroy hc hn =>
    obtain ⟨Rf, p₀, hj, -⟩ := hs.unfold.destroy _ _ hc
    exact hn ⟨Rf, p₀, hj⟩

end Pool

end SSA
