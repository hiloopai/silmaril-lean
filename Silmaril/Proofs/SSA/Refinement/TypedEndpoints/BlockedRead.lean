module

public import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Defs

/-! Witness the failure in **Neel Krishnaswami**'s *ssa-v2*
`notes/concurrent/refinement.md` §4.4 with local actions. -/

public section

namespace SSA.Refinement.TypedEndpoints.BlockedRead.Proofs

open Nom Pool.LocalOutcomes.Examples
open scoped ProdAlg Pointwise

theorem equivariant : machine.Equivariant := by
  intro π a w
  have eq := heap_equivariant π a w
  obtain ⟨k, v⟩ := a
  cases k
  case read =>
    change some ∅ = some ((fun x => π • x) '' ∅)
    rw [Set.image_empty]
  all_goals exact eq

theorem noInvent : machine.NoInvent := by
  intro a w O step z mem
  have law := heap_noInvent a w O
  obtain ⟨k, v⟩ := a
  cases k
  case read =>
    have eq : ∅ = O := Option.some.inj step
    rw [← eq] at mem
    exact mem.elim
  all_goals exact law step z mem

theorem localAct (a : (heapSig ℕ).Act) : machine.LocalAct a := by
  have law := heap_localAct a
  obtain ⟨k, v⟩ := a
  cases k
  case read =>
    refine ⟨fun _ _ => Option.some_ne_none _, ?_, ?_⟩
    · intro h g w O B b w' _ _ step mem
      rw [← show ∅ = O from Option.some.inj step] at mem
      exact mem.elim
    · intro h g w O B b w' h' g₂ w₂ _ _ step mem
      rw [← show ∅ = O from Option.some.inj step] at mem
      exact mem.elim
  all_goals exact ⟨law.safe, law.frame, law.move⟩

theorem sem_smul (π : FinPerm ℕ) (φ : Unit) (r : State) (hr : r ∈ sem φ) :
    π • r ∈ sem (π • φ) := by
  have eq : r = empty := hr
  subst r
  exact NomSepAlg.smul_emp π

theorem separation :
    machine.AgreeNom names choice (Tree.ret zero) peer.1 ∧
      machine.TEqRev sem (fun _ => {(zero, peer)}) (fun _ => ∅) names
        (Tree.thrF choice) (Tree.thrF (Tree.ret zero)) peer ∧
      ¬ NoFault.LeS machine sem (fun _ => ∅) names (Tree.thrF choice) (Tree.thrF (Tree.ret zero)) peer := by
  have pers := (localAct read).persAct
  have block : machine.step read peer.1 = some ∅ := rfl
  have ha : supp read ⊆ names := Finset.subset_union_left.trans Finset.subset_union_left
  have hx : supp zero ⊆ names := Finset.subset_union_right.trans Finset.subset_union_left
  have hh : supp peer.1 ⊆ names := Finset.subset_union_right
  exact ⟨blocked_agree Heap.w1 equivariant noInvent flip pers block ha hx hh,
    blocked_teq Heap.w1 equivariant noInvent flip pers block ha hx hh, blocked_not_le flip 0 zero block⟩

end SSA.Refinement.TypedEndpoints.BlockedRead.Proofs
