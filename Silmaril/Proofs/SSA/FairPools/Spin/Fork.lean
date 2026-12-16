module

public import Silmaril.SSA.FairPools.Spin.Defs
import Silmaril.Proofs.SSA.FairPools.Spin.Contention

/-! Reach the competing threads from an empty pool by allocation, CAS and fork. -/

public section

namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

private abbrev Act (A : Type) [DecidableEq A] [Infinite A] := (thrSig A (RAModelBridge.Sig A)).Act
private abbrev forkA : Act A := ⟨.inr .fork, PUnit.unit⟩
private abbrev splitAt (ℓ : A) : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit :=
  Tree.node forkA (Sum.elim (fun _ => contender ℓ) (fun _ => Tree.op (acq ℓ)))
private abbrev beginAt (ℓ : A) := Tree.node (acq ℓ) fun _ => splitAt ℓ

private theorem contender_perm (π : FinPerm A) (ℓ : A) : π • contender ℓ = contender (π • ℓ) := by
  unfold contender
  apply Tree.smul_dagger
  intro _
  simp only [Tree.smul_node, Tree.smul_ret]
  rfl

private theorem split_perm (π : FinPerm A) (ℓ : A) : π • splitAt ℓ = splitAt (π • ℓ) := by
  unfold splitAt
  erw [Tree.smul_node]
  congr 1
  funext y
  cases y with
  | inl t => exact contender_perm π ℓ
  | inr u => exact Tree.smul_op π (acq ℓ)

private theorem begin_perm (π : FinPerm A) (ℓ : A) : π • beginAt ℓ = beginAt (π • ℓ) := by
  unfold beginAt
  simp only [Tree.smul_node, split_perm]
  rfl

private theorem closed : HasSupp (race (A := A)) := by
  refine ⟨∅, fun π _ => ?_⟩
  unfold race
  erw [Tree.smul_node]
  congr 1
  funext ℓ
  change A at ℓ
  change π • beginAt (π⁻¹ • (ℓ : A)) = beginAt ℓ
  rw [begin_perm, smul_inv_smul]

private theorem support_begin (ℓ : A) : HasSupp (beginAt ℓ) := by
  refine ⟨supp ℓ,fun π hπ => ?_⟩
  rw [begin_perm,supp_supports ℓ π hπ]

private theorem support_split (ℓ : A) : HasSupp (splitAt ℓ) := by
  refine ⟨supp ℓ,fun π hπ => ?_⟩
  rw [split_perm,supp_supports ℓ π hπ]

private theorem fresh (s : State A PUnit) :
    ∃ ℓ, ℓ ∉ supp s.pool ∧ ℓ ∉ supp s.mem.heap ∧ Disjoint {ℓ} s.known := by
  obtain ⟨ℓ,h⟩ := Infinite.exists_notMem_finset (supp s.pool ∪ supp s.mem.heap ∪ s.known)
  simp only [Finset.mem_union, not_or] at h
  exact ⟨ℓ,h.1.1,h.1.2,Finset.disjoint_singleton_left.mpr h.2⟩

private theorem reach (root : A) :
    ∃ ℓ a c d e, root ≠ ℓ ∧ root ≠ a ∧ ℓ ≠ a ∧
      Takes root (startRace root) Thr.main {ℓ} c ∧ Takes root c Thr.main ∅ d ∧
      Takes root d Thr.main {a} e ∧ Position ℓ a 1 false e := by
  let s := startRace root
  have ht : s.pool.tree Thr.main = some race := St.tree_init_main closed
  obtain ⟨ℓ,hl,hh,hk⟩ := fresh s
  let c := snap (s.pool.setTree Thr.main (beginAt ℓ)) (s.words.insert ℓ .fresh)
    (s.mem.publish root (.inr ℓ)) (s.known ∪ {ℓ})
  have hc : Takes root s Thr.main {ℓ} c := ⟨_,_,_,_,.newlock ht hl hh,hk,rfl⟩
  have tc : c.pool.tree Thr.main = some (beginAt ℓ) :=
    St.tree_setTree_self (St.main_mem_threads s.pool) (support_begin ℓ)
  have wc : c.words.val ℓ = some Word.fresh := FMap.val_insert_self _ _ _
  let P := c.mem.view (.inr ℓ)
  let U := c.mem.view (.inl root) ⊔ P
  let w := Word.fresh.hit P U
  let d := snap (c.pool.setTree Thr.main (splitAt ℓ)) (c.words.insert ℓ w)
    (c.mem.install (.inl root) U) (c.known ∪ ∅)
  have hd : Takes root c Thr.main ∅ d :=
    ⟨_,_,_,_,.acquire tc wc (probe_true_iff.mpr ⟨rfl,rfl,rfl⟩),Finset.disjoint_empty_left _,rfl⟩
  have td : d.pool.tree Thr.main = some (splitAt ℓ) :=
    St.tree_setTree_self (St.main_mem_threads c.pool) (support_split ℓ)
  obtain ⟨a,ha,hg,hu⟩ := fresh d
  let v := d.pool.setTree Thr.main (contender ℓ)
  let e := snap (v.addThr a (Tree.op (acq ℓ))) d.words (d.mem.publish root (.inl a)) (d.known ∪ {a})
  have he : Takes root d Thr.main {a} e := ⟨_,_,_,_,.fork td ha hg,hu,rfl⟩
  have te : e.pool.tree (Sum.inl a) = some (Tree.op (acq ℓ)) :=
    St.tree_addThr_self v a ⟨_, Tree.supports_op (supp_supports (acq ℓ))⟩
  have we : e.words.val ℓ = some w := FMap.val_insert_self _ _ _
  have hr := Finset.disjoint_singleton_left.mp hk
  have hs := Finset.disjoint_singleton_left.mp hu
  change ℓ ∉ ({root} : Finset A) at hr
  change a ∉ ({root} : Finset A) ∪ {ℓ} ∪ ∅ at hs
  simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton, not_or] at hr hs
  refine ⟨ℓ,a,c,d,e,Ne.symm hr,Ne.symm hs.1,Ne.symm hs.2,hc,hd,he,?_⟩
  exact ⟨St.tree_setTree_self (St.main_mem_threads d.pool) (support_loop ℓ),
    te,rfl,⟨_,we,rfl,rfl⟩,Tree.ret,w,_,te,we,RA.Hist.add_msg_self _ _ _⟩

theorem fork_starvation (root : A) :
    ∃ ℓ a c d e, root ≠ ℓ ∧ root ≠ a ∧ ℓ ≠ a ∧
      Takes root (startRace root) Thr.main {ℓ} c ∧ Takes root c Thr.main ∅ d ∧
      Takes root d Thr.main {a} e ∧ ∀ b : Bool,
        ∃ p : Trace root PUnit, p.state 0 = e ∧ p.starves ℓ a ∧ p.fair .strong ∧
          p.propagates ∧ (if b then p.tagged else p.latest) := by
  obtain ⟨ℓ,a,c,d,e,hl,ha,hn,hc,hd,he,hp⟩ := reach root
  exact ⟨ℓ,a,c,d,e,hl,ha,hn,hc,hd,he,fun b => losing hp b⟩

end
end SSA.FairPools.Spin.Proofs
