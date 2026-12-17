module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolEnvHeap.lean
   Revision 773b180849813a2c6b48645439f8c85c8ed5727a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem prod_tok_env {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} (hg : g'.2 = g.2)
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ.part g') σ.slots z') : z'.2 = z.2 := by
  refine BigJoin.func (bigJoin_snd hz') ((bigJoin_snd hz).congr fun i _ => ?_)
  cases i with
  | env => exact hg.symm
  | _ => rfl

theorem FitsAt.env_heap {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    (h : FitsAt sem σ g z) (hg : g'.2 = g.2) (hz' : BigJoin (σ.part g') σ.slots z') :
    FitsAt sem σ g' z' := by
  have e := prod_tok_env hg h.prod hz'
  exact ⟨hz', ⟨fun a => by rw [e]; exact h.agree.hdls a, fun ℓ => by rw [e]; exact h.agree.cells ℓ,
    fun a Q ha => by rw [e]; exact h.agree.runs a Q ha,
    fun a Q p ha => by rw [e]; exact h.agree.stopped a Q p ha⟩, h.good, h.out⟩

theorem FitsAt.valSwap (hW : NomSepAlg.W1 𝔸 W) {own : W → Finset 𝔸} (hV : ValSwap own)
    {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} (h : FitsAt sem σ g z) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ own g.1, π a = a) :
    ∃ z', FitsAt sem σ (π • g.1, g.2) z' ∧ supp (𝔸 := 𝔸) z'.1 ⊆ supp z.1 ∪ supp (π • g.1) := by
  obtain ⟨e, he, hj⟩ := h.prod.take Cfg.env_mem_slots
  have hj0 : Join g e z := hj
  obtain ⟨w, hw⟩ := hV e.1 g.1 z.1 π (join_comm hj0.1) hπ
  have hj' : Join ((π • g.1, g.2) : Part 𝔸 W Fml) e (w, z.2) := ⟨join_comm hw, hj0.2⟩
  have he' : BigJoin (σ.part ((π • g.1, g.2) : Part 𝔸 W Fml)) (σ.slots.erase .env) e :=
    he.congr fun i hi => by
      rw [Cfg.part_env (σ := σ) (g := g) (π • g.1, g.2),
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  refine ⟨(w, z.2), FitsAt.env_heap h rfl (BigJoin.of_take Cfg.env_mem_slots he' hj'), ?_⟩
  show supp (𝔸 := 𝔸) w ⊆ supp z.1 ∪ supp (π • g.1)
  rw [hW _ _ _ hw, hW _ _ _ hj0.1]
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

theorem Fits.valSwap (hW : NomSepAlg.W1 𝔸 W) {own : W → Finset 𝔸} (hV : ValSwap own)
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} (h : Fits sem σ g) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ own g.1, π a = a) : Fits sem σ (π • g.1, g.2) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz', -⟩ := FitsAt.valSwap hW hV hz π hπ
  exact ⟨z', hz'⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem Step.env_heap [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' z' : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hg : g'.2 = g.2) (hz' : BigJoin (σ.part g') σ.slots z')
    (hsafe : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
        M.step ⟨k, v⟩ p.1 ≠ none ∧ Disjoint B (supp v))
    (hB : Disjoint B (supp z'.1)) : ∃ N', Step M sem σ g' t B N' σ' := by
  cases h with
  | @base k v κ p e z B b w' h' ht hbj hj hact hj' =>
    obtain ⟨hnf, hdv⟩ := hsafe k v κ p ht
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
    obtain ⟨e', he', hje'⟩ := hz'.take hts
    rw [Cfg.part_thr_of ht] at hje'
    have hje0 : Join p e' z' := hje'
    have hde : Disjoint B (supp e'.1) := by
      rw [hW _ _ _ hje0.1] at hB
      exact hB.mono_right Finset.subset_union_right
    obtain ⟨w₂', O₂, hj₂, hO₂, hmem₂⟩ := (hL ⟨k, v⟩).move hnf hj.1 hO hmem hBsub
      (by rw [ActSig.supp_act]; exact hdv) hBw hj' hje0.1 hde
    refine ⟨_, Step.base ht he' hje0 ⟨O₂, hO₂, hmem₂, ?_, hB⟩ hj₂⟩
    intro a ha
    have h1 := hBsub ha
    rw [supp_prod, hW _ _ _ hj'] at h1
    rw [supp_prod, hW _ _ _ hj₂]
    have hae : a ∉ supp e.1 := fun hx =>
      Finset.disjoint_left.1 hBw ha (by rw [hW _ _ _ hj.1]; exact Finset.mem_union_right _ hx)
    simp only [Finset.mem_union] at h1 ⊢
    tauto
  | @fork P Q κ p pc pp pp' z a T' ht hP hpc hj ha1 ha2 hact hz hza =>
    refine ⟨_, Step.fork ht hP hpc hj ha1 ha2 hact hz' ?_⟩
    rw [prod_tok_env hg hz hz']
    exact hza
  | stop ht htok hth hp => exact ⟨_, Step.stop ht htok hth hp⟩
  | stopRest ht htok hp hth hj => exact ⟨_, Step.stopRest ht htok hp hth hj⟩
  | ret ht => exact ⟨_, Step.ret ht⟩
  | join ht hact => exact ⟨_, Step.join ht hact⟩
  | detach ht hact => exact ⟨_, Step.detach ht hact⟩
  | newlock ht hact => exact ⟨_, Step.newlock ht hact⟩
  | acquire ht hact => exact ⟨_, Step.acquire ht hact⟩
  | release ht hact => exact ⟨_, Step.release ht hact⟩
  | destroy ht hact => exact ⟨_, Step.destroy ht hact⟩

theorem Step.valSwap [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a) {own : W → Finset 𝔸}
    (hV : ValSwap own) {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (hF : FitsAt sem σ g z) (h : Step M sem σ g t B N σ')
    (hsafe : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
        M.step ⟨k, v⟩ p.1 ≠ none ∧ Disjoint B (supp v))
    (hBz : Disjoint B (supp z.1)) (π : FinPerm 𝔸) (hπ : ∀ a ∈ own g.1, π a = a)
    (hBπ : Disjoint B (supp (π • g.1))) :
    ∃ N' z', FitsAt sem σ (π • g.1, g.2) z' ∧ Step M sem σ (π • g.1, g.2) t B N' σ' := by
  obtain ⟨z', hz', hsub⟩ := FitsAt.valSwap hW hV hF π hπ
  obtain ⟨N', hN'⟩ := Step.env_heap hW hL h (g' := (π • g.1, g.2)) rfl hz'.prod hsafe
    ((Finset.disjoint_union_right.2 ⟨hBz, hBπ⟩).mono_right hsub)
  exact ⟨N', z', hz', hN'⟩

end SC.Pool.Proofs

end SSA
