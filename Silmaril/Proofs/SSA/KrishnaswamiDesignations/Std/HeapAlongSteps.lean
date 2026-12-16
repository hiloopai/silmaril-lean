module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/HeapAlongSteps.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_step_read_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : Val 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (readA l)) w B (Tree.ret x) w' ↔
      w.val l = some x ∧ B = ∅ ∧ w' = w := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := Machine.step_op_iff.1 hs
    obtain rfl := Tree.ret_inj hx
    have hstep' : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = some O :=
      (mt_step SEOpD16.read l w).symm.trans hstep
    obtain ⟨v, e⟩ := read_ne_noneD16 (by rw [hstep']; exact Option.some_ne_none _)
    obtain ⟨hB, hb, hw⟩ := read_memD16 e hstep' hmem hsub
    exact ⟨e.trans (congrArg some hb.symm), hB, hw⟩
  · rintro ⟨e, hB, hw⟩
    rw [hB, hw]
    have e' : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = some {Res.mk ∅ (x, w)} := by
      rw [step_readD16, e]
      rfl
    exact Machine.step_op_iff.2 ⟨_, x, (mt_step SEOpD16.read l w).trans e', Set.mem_singleton _,
      Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩

theorem proof_step_write_iff {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (writeA l v)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.set l v := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := Machine.step_op_iff.1 hs
    have hstep' : (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w = some O :=
      (mt_step SEOpD16.write (l, v) w).symm.trans hstep
    have hl := write_ne_noneD16 (by rw [hstep']; exact Option.some_ne_none _)
    exact ⟨hl, write_memD16 hl hstep' hmem hsub⟩
  · rintro ⟨hl, rfl, rfl⟩
    have e' : (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w =
        some {Res.mk ∅ (PUnit.unit, w.set l v)} := by
      rw [step_writeD16, ite_eq_left hl]
      rfl
    exact Machine.step_op_iff.2 ⟨_, PUnit.unit, (mt_step SEOpD16.write (l, v) w).trans e',
      Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl⟩

theorem proof_step_alloc_iff {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (allocA v)) w B (Tree.ret x) w' ↔
      B = {x} ∧ x ∉ supp w ∧ x ∉ supp v ∧ w' = w.set x v := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, hda, hdw, hx⟩ := Machine.step_op_iff.1 hs
    obtain rfl := Tree.ret_inj hx
    have hstep' : (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w = some O :=
      (mt_step SEOpD16.alloc v w).symm.trans hstep
    rw [supp_allocA] at hda
    exact alloc_memD16 hstep' hmem hsub hda hdw
  · rintro ⟨rfl, hxw, hxv, rfl⟩
    refine Machine.step_op_iff.2 ⟨_, x, (mt_step SEOpD16.alloc v w).trans (step_allocD16 v w),
      ⟨x, hxw, hxv, rfl⟩, singleton_subset_supp_pair x _, ?_,
      Finset.disjoint_singleton_left.2 hxw, rfl⟩
    rw [supp_allocA]
    exact Finset.disjoint_singleton_left.2 hxv

theorem proof_step_free_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (freeA l)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.erase l := by
  constructor
  · intro hs
    obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := Machine.step_op_iff.1 hs
    have hstep' : (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w = some O :=
      (mt_step SEOpD16.free l w).symm.trans hstep
    have hl := free_ne_noneD16 (by rw [hstep']; exact Option.some_ne_none _)
    exact ⟨hl, free_memD16 hl hstep' hmem hsub⟩
  · rintro ⟨hl, rfl, rfl⟩
    have e' : (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w = some {Res.mk ∅ (PUnit.unit, w.erase l)} := by
      rw [step_freeD16, ite_eq_left hl]
      rfl
    exact Machine.step_op_iff.2 ⟨_, PUnit.unit, (mt_step SEOpD16.free l w).trans e',
      Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl⟩

end SC.Std

end SSA.Designated
