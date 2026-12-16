module

public import Silmaril.SSA.Refinement.Outbox.Standard
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms

/-! New Silmaril proof of H4 in Neel Krishnaswami's *ssa-v2*.
The support and owned-read arguments adapt Silmaril's earlier
`SSA.JoinInvariant` example to standard formulas. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Outbox.N5

open Nom SepAlg Machine
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

namespace Proofs

private theorem ret_support : Supports (↑D : Set A) (Tree.ret .unit : Code A) :=
  fun π _ => Tree.smul_ret π _

private theorem finish_support (hl : l ∈ D) : Supports (↑D : Set A) (finish l) := by
  refine Tree.supports_node_const ?_ ret_support
  intro π hπ
  exact congrArg (fun x => (⟨.inl (.inl Std.SEOpD16.read), x⟩ : (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).Act)) (hπ l hl)

private theorem join_support (hl : l ∈ D) {a : A} (ha : a ∈ D) :
    Supports (↑D : Set A) (Pool.joinN a (finish l)) := by
  refine Tree.supports_node_const ?_ (finish_support hl)
  intro π hπ
  exact congrArg (fun x => (⟨.inr .join, x⟩ : (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).Act)) (hπ a ha)

private theorem stop_support :
    Supports (↑D : Set A) (Pool.stopN (fun _ => ⊥) : Code A) :=
  Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)

private theorem program_support {Q : Std.Fml A} (hQ : Supports (↑D : Set A) Q) (hl : l ∈ D) :
    Supports (↑D : Set A) (program l Q) := by
  refine Pool.supports_node_fun ?_ ?_ (Finset.Subset.refl D)
  · intro π hπ
    exact congrArg (fun x => (⟨.inr .fork, (x, x)⟩ : (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).Act))
      (hQ π hπ)
  · intro π hπ x
    cases x with
    | inl a =>
      change π • Pool.joinN a (finish l) = Pool.joinN (π a) (finish l)
      rw [Pool.joinN, Pool.joinN, Tree.smul_node, finish_support hl π hπ]
      rfl
    | inr u => exact stop_support π hπ

private theorem finish_safe {v : Val A} {P : Set (Resources A)}
    (hl : l ∈ D) (hp : part l v ∈ P) :
    (M).SafeDRev sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅)
      D (finish l) (part l v) := by
  refine safeD_baseRev (finish_support hl) ?_
  intro g w hj
  have e := Heap.join_val hj (Std.single_val_self l v)
  refine ⟨?_, ?_⟩
  · intro bad
    exact Std.read_ne_none_ofD16 e ((Std.mt_stepD16 ..).symm.trans bad)
  · rintro B b w' ⟨_, hs, hm, hb, _⟩ _
    obtain ⟨_, _, rfl⟩ := Std.read_memD16 e ((Std.mt_stepD16 ..).symm.trans hs) hm hb
    exact ⟨_, hj, safeD_retRev ret_support hp⟩

private theorem program_safe {Q : Std.Fml A} (hQ : Supports (↑D : Set A) Q)
    (hl : l ∈ D) (hp : part l (.num 0) ∈ sem Q) {P : Set (Resources A)}
    (hP : sem Q ⊆ sem (occupied l) ∩ P) :
    (M).SafeDRev sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅) D (program l Q) (part l (.num 0)) := by
  refine safeD_forkRev (program_support hQ hl) (Std.precise Q) hp (join_emp _) fun a _ =>
    ⟨safeD_stopRev stop_support hp, ?_⟩
  intro p hj
  have hl' := Finset.mem_insert_of_mem (b := a) hl
  refine safeD_joinRev (join_support hl' (Finset.mem_insert_self ..)) hj ?_
  rintro q hq p' hj'
  have he := join_func hj' (join_comm (join_emp q))
  subst p'
  obtain ⟨⟨v, rfl⟩, hp'⟩ := hP hq
  exact finish_safe (Finset.mem_union_left _ hl') hp'

theorem safe {P : Set (Resources A)} (hl : l ∈ D) (hp : sem (occupied l) ⊆ P) :
    (M).SafeDRev sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅) D (wide l) (part l (.num 0)) :=
  program_safe (Q := occupied l) (fun _ hπ => congrArg occupied (hπ l hl)) hl ⟨_, rfl⟩ (fun _ h => ⟨h, hp h⟩)

theorem narrow (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => {x | x.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (program l (zero l)) (part l (.num 0)) := by
  refine program_safe (Q := zero l) (fun _ hπ => congrArg zero (hπ l hl)) hl rfl ?_
  rintro p rfl
  exact ⟨⟨_, rfl⟩, rfl⟩

theorem observations (hl : l ∈ D) :
    Pool.EquivSRev M sem (fun _ => ∅) D
      (wide l) (Tree.ret .unit) (part l (.num 0)) := by
  let r : Code A := Tree.ret .unit
  have hs : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅)
      D (wide l) (part l (.num 0)) := safe hl (Set.subset_univ _)
  have hr : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅)
      D (finish l) (part l (.num 0)) := finish_safe (P := Set.univ) hl trivial
  have hret : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅)
      D r (part l (.num 0)) := safeD_retRev ret_support trivial
  have h₁ : Pool.EquivSRev M sem (fun _ => ∅) D
      (wide l) (finish l) (part l (.num 0)) := by
    have e : wide l = Tree.node ⟨.inr .fork, (occupied l, occupied l)⟩
        (Pool.fjK (fun _ => ⊥) r (finish l)) := by
      simp only [wide, program, Pool.fjK, r, Tree.ret_bind]
    rw [e] at hs ⊢
    have h := Pool.EquivSRev.fork_join Heap.w1 Std.mt_equivariantD16 (Std.thr A).sem_smul
      (Tree.childStops_ret PUnit.unit) hs (by rwa [Tree.ret_bind])
    simpa only [Tree.ret_bind] using h
  refine h₁.trans (Pool.EquivSRev.of_cut Heap.w1 Std.mt_equivariantD16 Std.mt_noInventD16
    (Std.thr A).sem_smul (finish_support hl) ret_support hr hret ?_)
  have hmem := Std.agreeNom_readD16 (Std.single_val_self l (.num 0)) D
  rw [Std.act_readD16] at hmem
  have hc : Supports (↑D : Set A) (Tree.op (Std.readAD16 l) : Tree (Std.modelD16 A).sig.R (Val A)) := by
    apply Tree.supports_op
    intro π hπ
    exact congrArg Std.readAD16 (hπ l hl)
  have hh : supp (Heap.single l (.num 0)) ⊆ D := by
    simpa [Heap.supp_single, Val.supp_num] using hl
  let k : Val A → Tree (Std.modelD16 A).sig.R (Tree.End A (Std.Fml A) (Std.modelD16 A).sig PUnit.{1}) :=
    fun _ => Tree.ret (.inl .unit)
  have hk : FunSupports (↑D : Set A) k := fun π _ _ => Tree.smul_ret π _
  have h := AgreeNom.bind_ret_left Std.mt_equivariantD16 Std.mt_noInventD16 Heap.w1
    hc hh hk hmem
  erw [Tree.op, Tree.bind_node (R := (Std.modelD16 A).sig.R)] at h
  have ek : (fun b : Val A => (Tree.ret b).bind k) = k :=
    funext fun b => Tree.ret_bind b k
  erw [ek] at h
  erw [finish, Tree.cut_node (S := (Std.modelD16 A).sig) (.inl Std.SEOpD16.read)]
  simp only [Tree.cut_ret]
  exact h

end Proofs
end SSA.Refinement.Outbox.N5
