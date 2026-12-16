module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Steps
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Shares
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Support

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Machine NaturalOrder.Proofs
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {a : A} {R : Std.Fml A} {v : Val A}

private theorem deposit_safe (ha : a ∈ D) (hv : part l v ∈ sem R) :
    (M).SafeDRev sem (fun _ => ∅) (fun _ => sem (half a R)) D (deposit a)
      (Heap.single l v, (heldShare a R).2) := by
  have hsup : Supports (↑D : Set A) (deposit a) := fun π h => by rw [smul_deposit, h a ha]
  refine safeD_releaseRev (cl := ⟨1/2, true, R, Std.half_pos', Std.half_le_one⟩)
    hsup rfl (Std.precise R) (combine (Heap.single l v) (heldShare a R).2) hv
    (join_emp _) fun p hp => ?_
  have he := join_func hp (join_comm (join_emp (share a R)))
  subst p
  exact safeD_stopRev (Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)) rfl

theorem safe_write {t : Tok A (Std.Fml A)} {w : Val A} {r : Code A}
    (hs : Supports (↑D : Set A) (write l w r))
    (hk : ∀ K, D ⊆ K → (M).SafeDRev sem P Sp K r (Heap.single l w, t)) :
    (M).SafeDRev sem P Sp D (write l w r) (Heap.single l v, t) := by
  refine safeD_baseRev hs fun g h hj => ?_
  have he := Heap.mem_dom_of_eq_some (Heap.join_val hj (Std.single_val_self l v))
  refine ⟨fun bad => Std.write_ne_none_ofD16 he w ((Std.mt_stepD16 ..).symm.trans bad), ?_⟩
  rintro B b w' ⟨_, hh, hm, hb, _⟩ _
  obtain ⟨_, rfl⟩ := Std.write_memD16 he ((Std.mt_stepD16 ..).symm.trans hh) hm hb
  have upd := Heap.join_set hj (Finset.disjoint_left.mp hj.1 (Std.mem_dom_single ..)) w
  change Join ((Heap.single l v).set l w) _ _ at upd
  rw [Std.set_single] at upd
  exact ⟨_, upd, hk _ (Finset.subset_union_left.trans Finset.subset_union_left)⟩

private theorem inc_safe (hl : l ∈ D) (ha : a ∈ D) (he : sem R = sem (occupied l)) :
    (M).SafeDRev sem (fun _ => ∅) (fun _ => sem (half a R)) D (increment l a) (share a R) := by
  have hs : Supports (↑D : Set A) (increment l a) := fun π h => by rw [smul_inc, h l hl, h a ha]
  refine safeD_acquireRev (cl := ⟨1/2, false, R, Std.half_pos', Std.half_le_one⟩)
    hs rfl (join_comm (join_emp _)) ?_
  intro p hm u w hj hq
  obtain ⟨v, rfl⟩ := (he ▸ hm : p ∈ sem (occupied l))
  have eq := join_func hj (join_comm (join_emp (heldShare a R)))
  subst u
  have eq' := join_func hq (join_comm (combine (Heap.single l v) (heldShare a R).2))
  subst w
  refine safe_read ?_ fun K hK hv => safe_write ?_ fun J hJ => ?_
  · intro π h
    rw [smul_read π l _ (fun v => write (π l) (next v) (deposit (π a)))
      (fun v => by rw [smul_write, smul_next, smul_deposit]), h l (Finset.mem_union_left _ hl),
      h a (Finset.mem_union_left _ ha)]
  · intro π h
    rw [smul_write, smul_next, smul_deposit, h l (hK (Finset.mem_union_left _ hl)),
      h a (hK (Finset.mem_union_left _ ha)), (supp_supports v) π (fun x hx => h x (hv hx))]
  · exact deposit_safe (hJ (hK (Finset.mem_union_left _ ha))) (he.symm ▸ ⟨_, rfl⟩)

private theorem finish_safe {Q : Set (Val A × Resources A)} (hl : l ∈ D) (ha : a ∈ D)
    (he : sem R = sem (occupied l)) (hp : ∀ v, (v, part l v) ∈ Q) :
    (M).SafeDRev sem (fun _ => Q) (fun _ => ∅) D (finish l a) (full a R) := by
  have hs : Supports (↑D : Set A) (finish l a) := fun π h => by rw [smul_finish, h l hl, h a ha]
  refine safeD_destroyRev hs (join_comm (join_emp _)) fun p hm u hj => ?_
  have eq := join_func hj (join_comm (join_emp p))
  subst u
  obtain ⟨v, rfl⟩ := (he ▸ hm : p ∈ sem (occupied l))
  refine safe_read ?_ fun K _ hv => safeD_retRev ?_ (hp v)
  · intro π h
    rw [smul_read π l Tree.ret Tree.ret (Tree.smul_ret π), h l (Finset.mem_union_left _ hl)]
  · intro π h
    rw [Tree.smul_ret, (supp_supports v) π (fun x hx => h x (hv hx))]

private theorem par_safe {Q : Set (Val A × Resources A)} (hl : l ∈ D) (ha : a ∈ D)
    (hR : Supports (↑D : Set A) R) (he : sem R = sem (occupied l))
    (hp : ∀ v, (v, part l v) ∈ Q) :
    (M).SafeDRev sem (fun _ => Q) (fun _ => ∅) D (parallel l a R) (full a R) := by
  have hpar : Supports (↑D : Set A) (parallel l a R) :=
    fun π h => by rw [smul_parallel, h l hl, h a ha, hR π h]
  refine safeD_forkRev hpar (Std.precise _) rfl (halves a R) fun t _ =>
    ⟨inc_safe (Finset.mem_insert_of_mem hl) (Finset.mem_insert_of_mem ha) he, ?_⟩
  intro p hj
  have hpar' : Supports (↑(insert t D) : Set A)
      (spawn l a R fun u => Pool.joinN t (Pool.joinN u (finish l a))) := by
    intro π h
    have h' : ∀ x ∈ (↑D : Set A), π x = x := fun x hx => h x (Finset.mem_insert_of_mem hx)
    rw [smul_spawn π l a R _ (fun u => Pool.joinN (π t) (Pool.joinN u (finish (π l) (π a))))
      (fun _ => by rw [smul_join, smul_join, smul_finish]),
      h' l hl, h' a ha, hR π h', h t (Finset.mem_insert_self ..)]
  refine safeD_forkRev hpar' (Std.precise _) rfl hj fun u _ => ?_
  have hd : D ⊆ insert u (insert t D) := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  refine ⟨inc_safe (hd hl) (hd ha) he, fun w hw => ?_⟩
  have hs : Supports (↑(insert u (insert t D)) : Set A) (Pool.joinN u (finish l a)) :=
    fun π h => by rw [smul_join, smul_finish, h u (Finset.mem_insert_self ..), h l (hd hl), h a (hd ha)]
  have hs' : Supports (↑(insert u (insert t D)) : Set A) (Pool.joinN t (Pool.joinN u (finish l a))) :=
    fun π h => by rw [smul_join, hs π h, h t (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))]
  refine safeD_joinRev hs' (join_comm hw) ?_
  rintro _ rfl p' hj'
  refine safeD_joinRev (hs.mono (Finset.coe_subset.mpr Finset.subset_union_left)) (join_comm hj') ?_
  rintro _ rfl w' hw'
  have eq := join_func hw' (halves a R)
  subst w'
  exact finish_safe (Finset.mem_union_left _ (Finset.mem_union_left _ (hd hl)))
    (Finset.mem_union_left _ (Finset.mem_union_left _ (hd ha))) he hp

theorem sufficient {Q : Set (Val A × Resources A)} (hl : l ∈ D) (hR : Supports (↑D : Set A) R)
    (he : sem R = sem (occupied l)) (hp : ∀ v, (v, part l v) ∈ Q) :
    (M).SafeDRev sem (fun _ => Q) (fun _ => ∅) D (program l R) (part l (.num 0)) := by
  refine safeD_newlockRev (support_program hl hR) (Std.precise R)
    (he.symm ▸ ⟨_, rfl⟩) (join_emp _) fun a _ p hj => ?_
  have eq := join_func hj (join_comm (join_emp (full a R)))
  subst p
  exact par_safe (Finset.mem_insert_of_mem hl) (Finset.mem_insert_self ..)
    (hR.mono (Finset.coe_subset.mpr (Finset.subset_insert ..))) he hp

end SSA.Refinement.NaturalOrder.N8.Proofs
