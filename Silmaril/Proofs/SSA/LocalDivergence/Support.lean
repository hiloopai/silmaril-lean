module

public import Silmaril.SSA.LocalDivergence.Defs

/-! Bounding the support of Neel Krishnaswami's good pool. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}

theorem step_support (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (hs : Good M sem D σ g) {K : Finset A} (hσ : Supports (↑K : Set A) σ)
    (h : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    Supports (↑(K ∪ B) : Set A) σ' := by
  have he := h.supports hw hσ
  cases h with
  | @base k v κ p e z _ b w' y ht _ hj ha hk =>
    have safe := (hs.safe _ _ _ ht).unfold
    have hn := (safe.base k v κ rfl _ _ (join_emp _)).1
    have hdv : Disjoint B (supp v) :=
      Disjoint.mono_right (supp_subset (fun π hπ => Tree.supports_node_arg safe.sup π hπ)) hd
    have hb := BStep.base (sem := sem) ht hn hj.1 ha hk hdv subset_rfl
    simpa only [MvLbl.given, Finset.union_empty] using (hb.supports hw hm hi hσ).1
  | join _ hx | acquire _ hx | destroy _ hx =>
    exact he.mono (Finset.coe_subset.mpr (Finset.union_subset Finset.subset_union_left
      ((hx.given_subset (Cfg.supports_tbl hσ)).trans Finset.subset_union_left)))
  | _ => exact he

end SSA.LocalDivergence.Proofs
