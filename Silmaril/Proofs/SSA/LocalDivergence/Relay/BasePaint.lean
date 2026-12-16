module

public import Silmaril.SSA.LocalDivergence.Relay.Painted.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Machine.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-!
# Replaying register actions and tracking known names

These proofs use Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.BasePaint
open Nom Pool SepAlg

variable {X : Type} {σ σ' τ : Config X} {g p : PartR} {t y : ℤ} {c : Credit}
  {B N D : Finset ℤ}

theorem step_base {k : Op} {v : k.arg} {κ κ' : k.ret → Code X}
    (h : Painted y c σ τ) (hg : paint y c g = g) (hs : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hu : τ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ', paint y c p)) :
    ∃ (b : k.ret) (w : World), σ' = σ.setThr t (κ b) (w, p.2) ∧
      Step engine sem τ g t B N (τ.setThr t (κ' b) (paint y c (w, p.2))) := by
  obtain ⟨e, z, b, w', w, he, hj, ha, hw, rfl, hσ⟩ := hs.base_inv ht
  have he' := h.bigJoin hg he
  rw [← h.slots] at he'
  exact ⟨b, w, hσ, Step.base (z := paint y c z) hu he' (paint_join y c hj) ha hw⟩

theorem step_known [Nominal ℤ X] (hs : Step engine sem σ g t B N σ')
    (hσ : Supports (↑D : Set ℤ) σ) (hg : supp g ⊆ D) :
    D ∪ N = D ∪ B := by
  apply Finset.Subset.antisymm _ (Finset.union_subset_union_right hs.made_subset)
  apply Finset.union_subset Finset.subset_union_left
  cases hs with
  | fork | newlock => exact Finset.subset_union_right
  | ret | stop | stopRest | detach | release => exact Finset.empty_subset _
  | join _ ha | acquire _ ha | destroy _ ha =>
    exact (ha.given_subset (Cfg.supports_tbl hσ)).trans Finset.subset_union_left
  | @base k v κ p e z _ b w' h' ht he hj ha hw =>
    have hz : BigJoin (σ.part g) σ.slots z :=
      BigJoin.of_take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)) he
        (by rw [Cfg.part_thr_of ht]; exact hj)
    have hs := Cfg.supports_prod hσ (supports_iff_supp.mpr hg) hz
    have hz' : supp z.1 ⊆ D := supp_subset fun π hπ => congrArg Prod.fst (hs π hπ)
    have hv : supp (𝔸 := ℤ) (⟨k, v⟩ : sig.Act) ⊆ D := by
      rw [ActSig.supp_act]
      have harg := Tree.supports_node_arg (Cfg.supports_thr hσ ht).2.1
      exact supp_subset harg
    obtain ⟨O, hO, hb, _, _⟩ := ha
    have hn := noInvent _ _ O hO _ hb
    rw [Res.supp_mk] at hn
    apply Finset.union_subset (hz'.trans Finset.subset_union_left)
    intro a hm
    by_cases hB : a ∈ B
    · exact Finset.mem_union_right _ hB
    · exact Finset.mem_union_left _ (Finset.union_subset hv hz' (hn (Finset.mem_sdiff.mpr ⟨hm, hB⟩)))

end SSA.LocalDivergence.Relay.Proofs.BasePaint
