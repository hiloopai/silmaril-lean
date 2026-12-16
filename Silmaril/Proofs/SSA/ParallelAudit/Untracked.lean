module

public import Silmaril.SSA.ParallelAudit.Untracked.Defs
import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/-! New proof of **Neel Krishnaswami**'s unrestricted transfer example
in `lab-assertions-par.md` §8.7. The binder outlives the cell. -/

public section

namespace SSA.ParallelAudit.Untracked.Proofs

open Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem equivar : (machine 𝔸).Equivariant := withTake_equivariant heap_equivariant

omit [Infinite 𝔸] in
private theorem frees : FunSupports (Y := Tree (sig 𝔸).R Tick) (↑(∅ : Finset 𝔸) : Set 𝔸)
    (fun a : 𝔸 => (Tree.op (free 𝔸 a) : Tree (sig 𝔸).R Tick)) := by
  intro π _ a
  exact Tree.smul_op π (free 𝔸 a)

private theorem alloc_support : supp (𝔸 := 𝔸) (alloc 𝔸) = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))

private theorem allocates {w v : Heap 𝔸} {a : 𝔸} {B : Finset 𝔸}
    (ex : (machine 𝔸).Exits (Tree.op (alloc 𝔸)) w B a v) :
    B = {a} ∧ a ∉ supp w ∧ v = w.set a (.num 0) := by
  obtain ⟨O, step, mem, sub, _, dis⟩ := exits_op_iff.mp ex
  obtain ⟨h, hw, _, hv⟩ := alloc_mem (v := .num 0) step mem sub
    (by rw [Val.supp_num]; exact Finset.disjoint_empty_right _) dis
  exact ⟨h, hw, hv⟩

theorem temporary_exits {w : Heap 𝔸} {a : 𝔸} (h : a ∉ supp w) :
    (machine 𝔸).Exits (temporary 𝔸) w {a} Tick.tick w := by
  have hd : a ∉ w.dom := fun ha => h (Heap.dom_subset_supp _ ha)
  let v := w.set a (.num 0)
  have ex : (machine 𝔸).Exits (Tree.op (alloc 𝔸)) w {a} a v := by
    refine exits_op_iff.mpr ⟨_, rfl, ⟨a, h, ?_, rfl⟩, ?_, ?_, Finset.disjoint_singleton_left.mpr h⟩
    · simp [Val.supp_num]
    · change {a} ⊆ supp (𝔸 := 𝔸) (a, v)
      rw [supp_prod, supp_name]; exact Finset.subset_union_left
    · rw [alloc_support]; exact Finset.disjoint_empty_right _
  have ex' : (machine 𝔸).Exits (Tree.op (free 𝔸 a)) v ∅ Tick.tick w := by
    have he : (machine 𝔸).step (free 𝔸 a) v = some {Res.mk ∅ (Tick.tick, w)} := by
      change (heapMachine 𝔸).step ⟨.free, a⟩ v = _
      rw [step_free, ite_eq_left (by simp [v]), Heap.erase_set hd]
      rfl
    exact exits_op_iff.mpr ⟨_, he, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _⟩
  have he := ex.bind frees (Finset.disjoint_empty_right _) ex'
  rw [Finset.union_empty] at he
  exact he

private theorem eraseBinder {w : Heap 𝔸} {a : 𝔸} (ha : a ∉ supp w) :
    Res.mk {a} (Tick.tick, w) = Res.mk ∅ (Tick.tick, w) := by
  refine Res.mk_congr ?_
  intro b hb
  rw [supp_prod, supp_tick, Finset.empty_union] at hb
  simp [show b ≠ a from fun e => ha (e ▸ hb)]

theorem temporary_agree :
    (machine 𝔸).Agree (temporary 𝔸) (Tree.ret Tick.tick) Set.univ := by
  intro _ _ _ w _
  have hs := Tree.supports_op (supp_supports (𝔸 := 𝔸) (alloc 𝔸))
  refine out_eq_of_exits ?_ ((machine 𝔸).not_faults_ret)
    (not_diverges_op_bind equivar (a := alloc 𝔸) (fun a _ => not_diverges_op (a := free 𝔸 a)) w)
    ((machine 𝔸).not_diverges_ret) ?_
  · intro hf
    rcases Halts.of_bind equivar equivar.fault hs hf ∅ with h | ⟨B, a, v, ex, _, h⟩
    · exact Option.some_ne_none _ (faults_op_iff.mp h)
    change 𝔸 at a
    obtain ⟨_, _, rfl⟩ := allocates ex
    have hh := (faults_op_iff (M := machine 𝔸) (a := free 𝔸 a)).mp h
    change (heapMachine 𝔸).step ⟨.free, a⟩ _ = none at hh
    rw [step_free, ite_eq_left (by simp)] at hh
    cases hh
  intro o
  constructor
  · rintro ⟨_, _, _, ex, rfl⟩
    obtain ⟨_, a, _, _, _, _, ex, ef, _, he⟩ := Exits.of_bind equivar hs ex ∅
    change 𝔸 at a
    obtain ⟨rfl, ha, rfl⟩ := allocates ex
    obtain ⟨_, st, mem, sub, _, _⟩ := exits_op_iff.mp ef
    obtain ⟨rfl, rfl, rfl⟩ := free_mem (l := a) (by simp) st mem sub
    rw [Finset.union_empty, Heap.erase_set (fun h => ha (Heap.dom_subset_supp _ h)), eraseBinder ha] at he
    exact ⟨_, _, _, .ret _ _, he⟩
  · rintro ⟨_, _, _, ex, rfl⟩
    obtain ⟨rfl, rfl, hw⟩ := ((machine 𝔸).exits_ret_iff).mp ex
    rw [hw]
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
    exact ⟨_, _, _, temporary_exits ha, (eraseBinder ha).symm⟩

private theorem claim_exits (a : 𝔸) :
    (machine 𝔸).Exits (Tree.op (claim 𝔸)) Heap.empty ∅ a (Heap.single a (.num 0)) :=
  exits_op_iff.mpr ⟨_, rfl, ⟨a, _, _, rfl, join_comm (join_emp _), rfl⟩,
    Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

theorem bind_not_faults (w : Heap 𝔸) :
    ¬ (machine 𝔸).Faults ((temporary 𝔸).bind fun _ => Tree.op (claim 𝔸)) w := by
  intro hf
  have hs : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (temporary 𝔸) := by
    have hs := Tree.supports_bind (Tree.supports_op (supp_supports (𝔸 := 𝔸) (alloc 𝔸))) frees
    rw [alloc_support, Set.union_self] at hs
    exact hs
  rcases Halts.of_bind equivar equivar.fault hs hf ∅ with h | ⟨_, _, _, _, _, h⟩
  · have he := temporary_agree w (Set.mem_univ w) emp w (join_emp w)
    exact (machine 𝔸).not_faults_ret ((out_eq_iff'.mp he).1.mp h)
  · exact Option.some_ne_none _ (faults_op_iff.mp h)

theorem bound_exit : ∃ a : 𝔸,
    (machine 𝔸).Exits ((temporary 𝔸).bind fun _ => Tree.op (claim 𝔸))
      Heap.empty {a} a (Heap.single a (.num 0)) := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (supp (𝔸 := 𝔸) (Heap.empty : Heap 𝔸) ∪ supp (𝔸 := 𝔸) (claim 𝔸))
  rw [Finset.mem_union, not_or] at ha
  have hcont : FunSupports (↑(supp (𝔸 := 𝔸) (claim 𝔸)) : Set 𝔸)
      (fun _ : Tick => Tree.op (claim 𝔸)) :=
    fun π he _ => Tree.supports_op (supp_supports (claim 𝔸)) π he
  have ex := (temporary_exits ha.1).bind hcont (Finset.disjoint_singleton_left.mpr ha.2) (claim_exits a)
  rw [Finset.union_empty] at ex
  exact ⟨a, ex⟩

theorem bind_out_ne :
    (machine 𝔸).out ((temporary 𝔸).bind fun _ => Tree.op (claim 𝔸)) Heap.empty ≠
    (machine 𝔸).out (Tree.op (claim 𝔸)) Heap.empty := by
  intro eq
  obtain ⟨a, ex⟩ := bound_exit (𝔸 := 𝔸)
  have hn : ¬ (machine 𝔸).Faults (Tree.op (claim 𝔸)) Heap.empty :=
    fun h => Option.some_ne_none _ (faults_op_iff.mp h)
  have matchExit := ((out_eq_iff'.mp eq.symm).2 hn).1
  obtain ⟨O, st, mem⟩ := exitsTo_op_iff.mp ((matchExit _).mpr ⟨_, _, _, ex, rfl⟩)
  obtain rfl := Option.some.inj st
  obtain ⟨b, _, _, _, _, h⟩ := mem
  obtain ⟨π, _, hB⟩ := Res.mk_eq_mk.mp h
  have hx : a ∈ supp (𝔸 := 𝔸) (a, Heap.single a (.num 0)) := by
    rw [supp_prod, supp_name]; simp
  exact Finset.notMem_empty _ ((hB a hx).2.mp (Finset.mem_singleton_self a))

theorem not_noInvent : ¬ (machine 𝔸).NoInvent := by
  intro hI
  have hs := Tree.supports_op (supp_supports (𝔸 := 𝔸) (claim 𝔸))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (supp (𝔸 := 𝔸) (claim 𝔸) ∪ supp (𝔸 := 𝔸) (Heap.empty : Heap 𝔸))
  apply ha
  apply (claim_exits a).supp_subset hI hs
  rw [Res.supp_mk, Finset.sdiff_empty]
  change a ∈ supp (𝔸 := 𝔸) (a, Heap.single a (.num 0))
  rw [supp_prod, supp_name]; simp

end SSA.ParallelAudit.Untracked.Proofs
