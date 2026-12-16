module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Split
public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms

/-!
# Support and safety of the two squares

Adapts the Silmaril `PoolTraces.Uniformity` proofs for a divergent child and a writer.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

variable {X Y : Type}

theorem bindIssue (f : ℤ → Code X) (d : X → Code Y) (a) :
    Tree.bind (issue a f) d = issue a (fun k => Tree.bind (f k) d) := by
  unfold issue
  rw [Tree.bind_node]
  congr 1
  funext k
  unfold park
  erw [Tree.bind_node]
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ => exact Tree.bot_bind _

theorem projection (x : ℤ) :
    projected x = issue (.inr x) (fun _ => Tree.ret (.inr ())) := by
  unfold projected linked
  rw [bindIssue]
  simp only [Tree.ret_bind]
  rfl

variable [Nominal ℤ X] {π : FinPerm ℤ} {D : Finset ℤ} {p : Share}

theorem renPark (h0 : π 0 = 0) (k : ℤ) (c : Code X) :
    π • park k c = park (π k) (π • c) := by
  unfold park
  erw [Tree.smul_node_mk (S := thrSigF ℤ ℤ sig) π (.inr .fork) (k, 0)]
  change Tree.node (⟨.inr .fork, (π k, π 0)⟩ : (thrSigF ℤ ℤ sig).Act) _ = _
  rw [h0]
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ => exact Tree.smul_bot π

theorem renIssue (h0 : π 0 = 0) (a) {f f' : ℤ → Code X}
    (hf : ∀ k, π • f k = f' (π k)) : π • issue a f = issue (π • a) f' := by
  unfold issue
  rw [Tree.smul_node_mk (S := thrSigF ℤ ℤ sig) π (.inl (.inl true)) a]
  congr 1
  funext k
  change π • park (π⁻¹ k) (f (π⁻¹ k)) = _
  rw [renPark h0, hf, show π (π⁻¹ k) = k from π.toPerm.apply_symm_apply k]

theorem linkedSupp : FunSupports (↑({0} : Finset ℤ) : Set ℤ) linked := by
  intro π h x
  exact renIssue (h 0 (Finset.mem_singleton_self _)) _ (fun _ => Tree.smul_ret π _)

theorem rankedSupp : FunSupports (↑({0} : Finset ℤ) : Set ℤ) ranked := by
  intro π h x
  exact renIssue (h 0 (Finset.mem_singleton_self _)) _ (fun _ => Tree.smul_ret π _)

variable {Q : Finset ℤ → Set (Unit × Share)}

theorem safeIssue (a : Unit ⊕ ℤ) (f : ℤ → X) (hf : ∀ (π : FinPerm ℤ) k, π • f k = f (π k))
    (h0 : 0 ∈ D) (ha : Supports (↑D : Set ℤ) a) (he : ∃ i, p.1 = writer i) (hp : supp p ⊆ D) :
    machine.SafeDRev sem (fun D => sumPost (Q D)
      (Machine.namesPost (entries X) D)) (fun _ => ∅) D
      (issue a fun k => Tree.ret (.inr (f k))) p := by
  apply (Machine.SafeDRev.iff_pinned precise).mpr
  let r := fun k => (Tree.ret (.inr (f k)) : Code (Unit ⊕ X))
  have hr (π : FinPerm ℤ) k : π • r k = r (π k) := by
    simp only [r, Tree.smul_ret, Sum.smul_inr, hf]
  apply Machine.safeD_base (show Supports (↑D : Set ℤ) (issue a r) from fun π hπ => by
    rw [renIssue (hπ 0 h0) a (hr π), ha π hπ])
  obtain ⟨i, h⟩ := he
  intro g w hj
  have hi : w.val.2.1.n = i + 1 := writer_of_join (h.symm ▸ rfl) hj
  refine ⟨?_, ?_⟩
  · change machine.step (alloc a) w ≠ none
    rw [alloc_step, plain_def (by omega)]
    exact Option.some_ne_none _
  intro B k w' hs _
  change ℤ at k
  obtain ⟨_, j, v, _, wr⟩ := actInv hs
  have eq : i = j := Nat.succ.inj (hi.symm.trans wr.1)
  subst j
  let U := D ∪ supp (𝔸 := ℤ) w ∪ supp (𝔸 := ℤ) (k, w')
  have hD : D ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hk : k ∈ U := Finset.mem_union_right _ (by simp [supp_prod, supp_name])
  have hpark : Supports (↑U : Set ℤ) (park k (r k)) := by
    intro π hπ
    rw [renPark (hπ 0 (hD h0)), hr, hπ k hk]
  let P : Share := (writer (i+1), p.2)
  have jpart : Join (ticket k (i, v), emp) P (issued k (i, v), p.2) :=
    ⟨splitBundle _ _ _, join_comm (join_emp _)⟩
  refine ⟨_, issuePart h hj wr, Machine.safeD_fork hpark (precise k) ⟨_, rfl⟩ jpart ?_⟩
  intro b _
  refine ⟨Machine.safeD_bot _ _ _ _, fun pp hj => Machine.safeD_ret ?_ ?_⟩
  · intro π hπ
    exact (hr π k).trans (congrArg r (hπ k (Finset.mem_insert_of_mem hk)))
  · have hh : pp.1 = writer (i+1) := join_func hj.1 (join_emp P.1)
    refine ⟨⟨_, hh⟩, ?_⟩
    have sub : supp (𝔸 := ℤ) P ⊆ D := by
      have eq : P = (advance p.1, p.2) := by rw [h]; rfl
      rw [eq, supp_prod, advance_supp, ← supp_prod]
      exact hp
    rw [part_W1 w1 _ _ _ hj, supp_hdl, supp_name]
    exact Finset.union_subset ((sub.trans hD).trans (Finset.subset_insert _ _))
      (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 (hD h0)))

end Proofs

end SSA.Refinement.Uniform
