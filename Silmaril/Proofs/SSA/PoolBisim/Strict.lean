module

public import Silmaril.SSA.PoolBisim.Defs
public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Thms
import Silmaril.Proofs.SSA.PoolBisim.Bridge
import Silmaril.Proofs.SSA.PoolBisim.Inversion
import Silmaril.Proofs.SSA.PoolBisim.Refine

/-!
# Strict first-segment refinement below a fresh fork

New example based on Neel Krishnaswami's token machine and
`refNom_bot_freeBot` in *ssa-v2*, `lean/SSA/Thread/DetCounterDiv.lean`.
The fork argument adapts `teq_fork_stop` in `lean/SSA/Thread/TEq.lean`.
-/

public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Machine Machine.DetCounter
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "World" => Machine.DetCounter.Tok
local notation "U" => PUnit

private theorem safe_free {sem : U → Set (Part 𝔸 World U)} {Q Sp} (D : Finset 𝔸) :
    (mach 𝔸).SafeD sem Q Sp D (Tree.thrF freeBot) (.held, emp) := by
  have hc : Supports (↑D : Set 𝔸) (Tree.thrF (𝔸 := 𝔸) (Fml := U) freeBot) :=
    Tree.thrF_supports (fun π _ => smul_freeBot π)
  rw [freeBot, Tree.thrF_node] at hc ⊢
  apply safeD_base hc
  intro g w hj
  obtain ⟨rfl, rfl⟩ := join_held hj
  refine ⟨Option.some_ne_none _, fun B b w' _ _ => ⟨w', join_emp w', ?_⟩⟩
  rw [Tree.thrF_bot]
  exact safeD_bot _ _ _ _

theorem strict_fork (D : Finset 𝔸) :
    let p : Part 𝔸 World U := (.held, emp)
    let sem := fun _ : U => ({p} : Set (Part 𝔸 World U))
    let fork := fun b : Tree sig.R U =>
      Tree.node (⟨.inr .fork, (PUnit.unit, PUnit.unit)⟩ : (thrSigF 𝔸 U sig).Act)
        (Sum.elim (fun _ => Tree.ret PUnit.unit) (fun _ => Tree.thrF b))
    (mach 𝔸).TRef sem (fun _ => Set.univ) (fun _ => ∅) D (fork ⊥) (fork freeBot) p ∧
      Pool.Le (mach 𝔸) sem D (fork ⊥) (fork freeBot) p ∧
      ¬ (mach 𝔸).TRef sem (fun _ => Set.univ) (fun _ => ∅) D (fork freeBot) (fork ⊥) p := by
  intro p sem fork
  have hp (G : Finset 𝔸) : supp p ⊆ G := by
    simp only [p, supp_prod, supp_tok, supp_emp, Finset.union_empty, Finset.empty_subset]
  have hsem (π : FinPerm 𝔸) (φ : U) (k : Part 𝔸 World U) (hk : k ∈ sem φ) :
      π • k ∈ sem (π • φ) := by
    obtain rfl : k = p := hk
    exact smul_eq_of_fixes_supp fun a ha => (Finset.notMem_empty a (hp ∅ ha)).elim
  have pre : Precise sem PUnit.unit := fun _ _ _ hx hy _ _ => Eq.trans hx (Eq.symm hy)
  have child (G : Finset 𝔸) :
      (mach 𝔸).TRef sem (fun _ => ∅) (fun _ => sem PUnit.unit) G
        (Tree.thrF (⊥ : Tree sig.R U)) (Tree.thrF freeBot) p := by
    apply ref_thrF mach_equivariant mach_noInvent tok_w1 (hp G) (fun π _ => Tree.smul_bot π)
      (fun π _ => smul_freeBot π) _ (safe_free G) (refNom_bot_freeBot G)
    rw [Tree.thrF_bot]
    exact safeD_bot _ _ _ _
  have hret (G : Finset 𝔸) : Supports (↑G : Set 𝔸)
      (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 U sig).R U) := fun π _ => Tree.smul_ret π _
  have safe (b : Tree sig.R U)
      (hb : ∀ G, (mach 𝔸).SafeD sem (fun _ => ∅) (fun _ => sem PUnit.unit) G (Tree.thrF b) p) :
      (mach 𝔸).SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (fork b) p := by
    have hs : Supports (↑D : Set 𝔸) (fork b) := by
      refine Pool.supports_node_fun (fun _ _ => rfl) ?_ subset_rfl
      intro π hπ r
      cases r with
      | inl _ => exact hret D π hπ
      | inr _ => exact (hb D).supports π hπ
    exact safeD_fork hs pre rfl (join_emp p) fun a _ =>
      ⟨hb (insert a D), fun _ _ => safeD_ret (hret _) (Set.mem_univ _)⟩
  have forward : (mach 𝔸).TRef sem (fun _ => Set.univ) (fun _ => ∅)
      D (fork ⊥) (fork freeBot) p := by
    refine ref_thr (hp D) (safe _ fun G => (child G).unfold.safe)
      (safe _ fun G => (child G).unfold.safe') ?_
    rintro G _ r m G' k ⟨pc, pp, hpc, hj, a, _, rfl, h⟩
    obtain rfl : pc = p := hpc
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hj'⟩
    · exact child _
    · have hW : NomSepAlg.W1 𝔸 (Part 𝔸 World U) := part_W1 tok_w1
      have hpp : supp pp ⊆ G := by
        have hu := hp G
        rw [hW _ _ _ hj] at hu
        exact Finset.subset_union_right.trans hu
      apply TEq.tRef
      refine TEq.ret ?_ (hret _) (Set.mem_univ _)
      rw [hW _ _ _ hj', supp_hdl]
      exact Finset.union_subset (hpp.trans (Finset.subset_insert _ _))
        (Finset.insert_subset_insert _ (Pool.supports_iff_supp.1 (fun _ _ => rfl)))
  refine ⟨forward, ref_le tok_w1 mach_persAct mach_equivariant mach_noInvent hsem forward, ?_⟩
  intro rev
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  have revChild := ref_node_inv rev subset_rfl (Sum.inr PUnit.unit) (.child PUnit.unit) (insert a D) p
    ⟨p, emp, rfl, join_emp p, a, ha, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  exact not_agreeNom_bot_freeBot (insert a D) (agreeNom_iff.2
    ⟨refNom_bot_freeBot _, ref_nom mach_equivariant mach_noInvent tok_w1 revChild⟩)

end SSA.PoolBisim.Proofs
