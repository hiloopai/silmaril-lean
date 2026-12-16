module

public import Silmaril.SSA.HeapOwnership.Defs
import Silmaril.Proofs.SSA.HeapOwnership.Release

/-! Whole-heap observations for the A5 tests. New comparisons using
Neel Krishnaswami's `Machine.out`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapOwnership.Proofs

open Nom SepAlg SSA.Std Machine

variable {A : Type} [DecidableEq A] [Infinite A] {h : Heap A} {l m : A} {v w : Val A}
  {X : Type} [Nominal A X]

private theorem out_fault {a : (model A).sig.Act} (k : (model A).sig.R a → (model A).T X)
    (hf : (model A).Mt.step a h = none) :
    (model A).Mt.out ((Tree.op a).bind k) h = none := by
  have f : (model A).Mt.Faults ((Tree.op a).bind k) h := by
    rw [Tree.op, Tree.bind_node]
    exact ⟨_, _, _, _, .refl _ _, rfl, hf⟩
  rw [Machine.out, ite_eq_left f]

private theorem writes_cell (hl : l ∈ h.dom) (v : Val A) :
    (model A).Mt.step (writeA l v) h = some {Res.mk ∅ (PUnit.unit, h.set l v)} :=
  (mt_step SEOp.write (l, v) h).trans ((SSA.Std.step_write l v h).trans (ite_eq_left hl))

theorem write_agree (l : A) (v w : Val A) :
    (model A).Mt.Agree (writes l v w) (writeT l w) Set.univ := by
  intro _ _ _ t _
  by_cases hl : l ∈ t.dom
  · have hk := supports_writeT (v := w) (Finset.mem_insert_self l (supp w))
      (Finset.subset_insert ..)
    have eq : (model A).Mt.out (writes l v w) t = (model A).Mt.out (writeT l w) (t.set l v) :=
      out_op_bind_uniq mt_equivariant mt_noInvent (fun π f _ => hk π f) (writes_cell hl v)
    have hl' : l ∈ (t.set l v).dom := by simp
    have out (z : Heap A) (hz : l ∈ z.dom) :
        (model A).Mt.out (writeT l w) z = (model A).Mt.out (Tree.ret PUnit.unit) (z.set l w) :=
      out_op_uniq mt_equivariant mt_noInvent (writes_cell hz w)
    rw [eq, out _ hl', out _ hl, set_set]
  · have hf (a : Val A) : (model A).Mt.step (writeA l a) t = none :=
      (mt_step SEOp.write (l, a) t).trans ((SSA.Std.step_write l a t).trans (ite_eq_right hl))
    have e : (model A).Mt.out (writes l v w) t = none := out_fault _ (hf v)
    have fault : (model A).Mt.Faults (writeT l w) t := faults_op_iff.mpr (hf w)
    rw [e, Machine.out, ite_eq_left fault]

private theorem out_exhale_bad (hl : h.val l ≠ some v) (k : PUnit → (model A).T X) :
    (model A).Mt.out (((model A).exhale .unit (ptF l v)).bind k) h = none := by
  apply out_fault (a := exhaleA .unit (ptF l v)) k
  have e := withGhostT_step_exhale (M₀ := mach A) (ptF_determinate l v) h
  apply e.trans
  by_contra ne
  obtain ⟨_, _, _, _, j, rfl, _⟩ := orFault_ne_none ne
  exact hl (of_join_single j).1

private theorem out_release {F : Fam A ((model A).ty .unit) (Heap A)}
    {k : PUnit → (model A).T X} {D : Finset A} (hd : F.Determinate)
    (hl : h.val l = some v) (hp : Heap.single l v ∈ F.sat PUnit.unit)
    (hk : FunSupports (↑D : Set A) k) :
    (model A).Mt.out (((model A).exhale .unit F).bind k) h =
      (model A).Mt.out (k PUnit.unit) (h.erase l) :=
  out_op_bind_uniq mt_equivariant mt_noInvent hk
    (withGhostT_step_exhale_of Heap.w1 hd (join_erase_single hl) hp)

theorem havoc_out (hw : h.val l = some w) (hne : w ≠ v) (u : X) :
    (model A).Mt.out (havocExhale l v u) h = none ∧
      (model A).Mt.out (weakExhale l u) h = some {some (Res.mk ∅ (u, h.erase l))} := by
  constructor
  · rw [havocExhale, Ref.Model.havocT, Tree.bind_assoc]
    exact out_exhale_bad (by simp [hw, hne]) _
  · have hu := supports_ret_of_supp (𝔸 := A) (S := (model A).sig) (x := u) Finset.Subset.rfl
    exact (out_release (ptAnyF_determinate l) hw ⟨w, rfl⟩ (fun π f _ => hu π f)).trans
      ((model A).Mt.out_ret u (h.erase l))

theorem exhales_out (hlm : l ≠ m) (v w : Val A) (h : Heap A) :
    (model A).Mt.out (exhales l v m w) h =
      if h.val l = some v ∧ h.val m = some w then
        some {some (Res.mk ∅ ((PUnit.unit, PUnit.unit), (h.erase l).erase m))}
      else none := by
  by_cases hl : h.val l = some v
  · have hk := supports_exhale_ret (S₀ := asig A) (𝓠 := ptF m w)
      (u := (PUnit.unit, PUnit.unit)) (n := supp (ptF m w)) Finset.Subset.rfl
      (supp_subset fun _ _ => rfl)
    have eq : (model A).Mt.out (exhales l v m w) h =
        (model A).Mt.out (((model A).exhale .unit (ptF m w)).bind
          fun y => Tree.ret (PUnit.unit, y)) (h.erase l) :=
      out_release (ptF_determinate l v) hl rfl (fun π fix _ => hk π fix)
    rw [eq]
    have rem : (h.erase l).val m = h.val m := by simp [Heap.erase_val, hlm.symm]
    by_cases hm : h.val m = some w
    · rw [ite_eq_left ⟨hl, hm⟩]
      exact (out_release (D := ∅) (ptF_determinate m w) (rem.trans hm) rfl
        (fun π _ y => Tree.smul_ret π (PUnit.unit, y))).trans
        ((model A).Mt.out_ret (PUnit.unit, PUnit.unit) _)
    · rw [ite_eq_right (fun e => hm e.2)]
      exact out_exhale_bad (rem ▸ hm) _
  · rw [ite_eq_right (fun e => hl e.1)]
    exact out_exhale_bad hl _

theorem exhales_agree (hlm : l ≠ m) (v w : Val A) :
    (model A).Mt.Agree (exhales l v m w) (exhalesRev l v m w) Set.univ := by
  intro _ _ _ t _
  have commute : (t.erase m).erase l = (t.erase l).erase m := by
    apply Heap.ext_val
    funext a
    by_cases ha : a = l <;> simp [Heap.erase_val, ha]
  -- The two slots are both units.
  change _ = (model A).Mt.out (exhales m w l v) t
  rw [exhales_out hlm, exhales_out hlm.symm, commute]
  simp only [and_comm]

end SSA.HeapOwnership.Proofs
