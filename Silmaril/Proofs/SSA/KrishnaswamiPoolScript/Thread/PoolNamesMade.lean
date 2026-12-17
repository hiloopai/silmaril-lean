module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolNamesMade.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool.Proofs

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem Step.supports_made (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N s : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hσ : Supports (↑s : Set 𝔸) σ)
    (hsafe : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
        M.step ⟨k, v⟩ p.1 ≠ none ∧ Disjoint B (supp v)) :
    Supports (↑(s ∪ B) : Set 𝔸) σ' := by
  have key : N ⊆ s ∪ B → Supports (↑(s ∪ B) : Set 𝔸) σ' := fun hN =>
    (h.supports hW hσ).mono (Finset.coe_subset.2
      (Finset.union_subset Finset.subset_union_left hN))
  cases h with
  | @base k v κ p e z B b w' h' ht hbj hj hact hj' =>
    obtain ⟨hnf, hdv⟩ := hsafe k v κ p ht
    obtain ⟨hts, hc, hp⟩ := Cfg.supports_thr hσ ht
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
    have hv : supp v ⊆ s :=
      supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k) hc)
    have ep : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2

    obtain ⟨O₂, hO₂, hmem₂⟩ := (hM ⟨k, v⟩).move hnf hj.1 hO hmem hBsub
      (by rw [ActSig.supp_act]; exact hdv) hBw hj' (join_emp p.1) (join_emp h')
      (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
    have hres := hI ⟨k, v⟩ p.1 O₂ hO₂ _ hmem₂
    rw [Res.supp_mk, ActSig.supp_act] at hres
    have hbh : supp (𝔸 := 𝔸) (b, h') ⊆ s ∪ B := by
      intro a ha
      by_cases haB : a ∈ B
      · exact Finset.mem_union_right _ haB
      · rcases Finset.mem_union.1 (hres (Finset.mem_sdiff.2 ⟨ha, haB⟩)) with h1 | h1
        · exact Finset.mem_union_left _ (hv h1)
        · exact Finset.mem_union_left _ (hp (ep ▸ Finset.mem_union_left _ h1))
    rw [supp_prod] at hbh
    have hb : Supports (↑(s ∪ B) : Set 𝔸) b :=
      (supp_supports b).mono (Finset.coe_subset.2 (Finset.subset_union_left.trans hbh))
    refine Cfg.supports_setThr
      (hσ.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := B))))
      (Finset.mem_coe.2 (Finset.mem_union_left _ hts))
      (Tree.supports_sub_of_supports hc Finset.subset_union_left hb) (supports_iff_supp.2 ?_)
    intro x hx
    rw [supp_prod] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hbh (Finset.mem_union_right _ hx)
    · exact Finset.mem_union_left _ (hp (ep ▸ Finset.mem_union_right _ hx))
  | fork => exact key (Finset.subset_union_right)
  | stop => exact key (Finset.empty_subset _)
  | stopRest => exact key (Finset.empty_subset _)
  | ret => exact key (Finset.empty_subset _)
  | join ht hact =>
    refine key ?_
    cases hact with
    | join a Q pq hj hth hj' =>
      exact (ThrE.supp_of_stopped (Tbl.supports_th (Cfg.supports_tbl hσ) hth).2.2).trans
        Finset.subset_union_left
  | detach => exact key (Finset.empty_subset _)
  | newlock => exact key (Finset.subset_union_right)
  | acquire ht hact =>
    refine key ?_
    cases hact with
    | acquire ℓ cl r hh hj hlk hj₁ hj' =>
      exact (LockE.supp_of_free (Tbl.supports_lk (Cfg.supports_tbl hσ) hlk).2.2).trans
        Finset.subset_union_left
  | release => exact key (Finset.empty_subset _)
  | destroy ht hact =>
    refine key ?_
    cases hact with
    | destroy ℓ R r hj hlk hj' =>
      exact (LockE.supp_of_free (Tbl.supports_lk (Cfg.supports_tbl hσ) hlk).2.2).trans
        Finset.subset_union_left

variable {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

theorem reach_supports_made (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {U : Finset 𝔸}
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (hS : Sound M sem E u) (hU : U ⊆ u.1) {s : Finset 𝔸} (hσ : Supports (↑s : Set 𝔸) u.2.1)
    (hsU : Disjoint s U) :
    U ⊆ u'.1 ∧ ∃ s' : Finset 𝔸, s ⊆ s' ∧ Supports (↑s' : Set 𝔸) u'.2.1 ∧ Disjoint s' U := by
  induction hr with
  | refl => exact ⟨hU, s, Finset.Subset.refl _, hσ, hsU⟩
  | @tail x y hux ht ih =>
    obtain ⟨hUx, s', hss', hσ', hs'U⟩ := ih
    have hSx : Sound M sem E x := hS.reach hux
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk D σ σ' q t B N z hF hs hd =>
        have hBU : Disjoint B U :=
          (hd.mono_right Finset.subset_union_left).mono_right hUx
        refine ⟨hUx.trans (Finset.subset_union_left.trans Finset.subset_union_left), s' ∪ B,
          hss'.trans Finset.subset_union_left, ?_, Finset.disjoint_union_left.2 ⟨hs'U, hBU⟩⟩
        refine Step.supports_made hW hI hM hs hσ' fun k v κ p ht => ?_
        obtain ⟨hnf, hsup⟩ := hSx.thread ht
        exact ⟨not_thrFault_step hnf, (hd.mono_right Finset.subset_union_left).mono_right
          (supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := Sum.inl k) hsup))⟩
    · cases hm with
      | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
        have hgiv : l.given ⊆ s' := hmv.given_subset hσ'
        have hl : l.names ⊆ s' ∪ (l.names \ U) := fun a ha => by
          by_cases haU : a ∈ U
          · exact Finset.mem_union_left _ (hgiv (hE q B N l acc q' hm a ha haU))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ha, haU⟩)
        refine ⟨hUx.trans (Finset.subset_union_left.trans Finset.subset_union_left),
          s' ∪ (l.names \ U), hss'.trans Finset.subset_union_left,
          hmv.supports (hσ'.mono (Finset.coe_subset.2 Finset.subset_union_left)) hl,
          Finset.disjoint_union_left.2 ⟨hs'U, Finset.sdiff_disjoint⟩⟩

theorem reach_given_apart (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {U : Finset 𝔸}
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (hS : Sound M sem E u) (hU : U ⊆ u.1) {s : Finset 𝔸} (hσ : Supports (↑s : Set 𝔸) u.2.1)
    (hsU : Disjoint s U) {l : MvLbl 𝔸 W Fml X} {σ'' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (hmv : Move sem u'.2.1 g l σ'' g') : Disjoint l.given U := by
  obtain ⟨-, s', -, hσ', hs'U⟩ := reach_supports_made hW hI hM hE hr hS hU hσ hsU
  exact hs'U.mono_left (hmv.given_subset hσ')

end SSA.SC.Pool.Proofs
