module

public import Silmaril.Proofs.SSA.DeadStorePremise.Refill
public import Silmaril.Proofs.SSA.DeadStorePremise.Restore

/-! The zero choice attains every exit. Other refills add none, even with bound pointers. -/

@[expose] public section
namespace SSA.DeadStorePremise.Proofs

open Nom Ref SepAlg Machine SSA.Std
open scoped Pointwise
noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {γ : (model 𝔸).env Context} {v : Val 𝔸} {w g : Heap 𝔸} {l : 𝔸}

private theorem refill_out (hl : (model 𝔸).val addr γ = l) (h : l ∉ g.dom) :
    (model 𝔸).M.OutIs ((refill l).bind fun _ => (region 𝔸).den γ) g
      (results (.num 0) (g.set l (.num 0))) := by
  let t := g.set l (.num 0)
  let D := supp (𝔸 := 𝔸) γ ∪ (supp (ptAnyF l) ∪ supp t)
  let f := fun (u : Heap 𝔸) => results ((u.val l).getD (.num 0)) t
  have k : ∀ B x u, (model 𝔸).M.Exits (refill l) g B x u → Disjoint B D →
      (model 𝔸).M.OutIs ((region 𝔸).den γ) u (f u) := by
    intro B x u j d
    obtain ⟨a, i, r⟩ := refill_cell j ((d.mono_right Finset.subset_union_right).mono_right Finset.subset_union_left)
    have p := region_out hl i
    have q : u.set l (.num 0) = t := by rw [r, set_set]
    rw [q] at p
    simpa only [f, i, Option.getD_some] using p
  have a : (model 𝔸).M.OutIs (refill l) g (inhaleSet (ptAnyF l) g) :=
    outIs_op (a := inhaleA .unit (ptAnyF l)) rfl
  have s := Tree.supports_op (supp_supports (𝔸 := 𝔸) (inhaleA .unit (ptAnyF l)))
  have z := a.bind equiv invent s (d := fun _ => (region 𝔸).den γ)
    (fun π i _ => (region 𝔸).supports_den γ π i) D Finset.subset_union_left
    (O' := fun _ _ u => f u) k
  apply z.congr
  ext o
  constructor
  · rintro ⟨B, _, u, _, _, d, ⟨x, _, rfl⟩, rfl⟩
    exact ⟨x, .inr rfl, hide x ((d.mono_right Finset.subset_union_right).mono_right Finset.subset_union_right)⟩
  · intro j
    refine ⟨∅, PUnit.unit, t, o, refill_zero h, Finset.disjoint_empty_left _, ?_, (Res.nu_empty o).symm⟩
    simpa only [f, t, Heap.set_val, ite_true, Option.getD_some] using j

theorem havocked_out (hl : (model 𝔸).val addr γ = l) (h : w.val l = some v) :
    (model 𝔸).M.OutIs ((havocked 𝔸).den γ) w (results (.num 0) (w.set l (.num 0))) := by
  let g := w.erase l
  have j : Join g (Heap.single l v) w := join_erase_single h
  obtain ⟨_, t, r, _⟩ := of_join_single j
  have ex : (model 𝔸).M.step (exhaleA .unit (ptAnyF l)) w = some {Res.mk ∅ (PUnit.unit, g)} := by
    change orFault (exhaleSet (ptAnyF l) w) = _
    rw [exhaleSet_eq (ptAnyF_determinate l) (e := PUnit.unit) j ⟨v, rfl⟩ Heap.w1, orFault_singleton]
    rfl
  have i := refill_out hl t
  have q : w.set l (.num 0) = g.set l (.num 0) := by rw [r, set_set]
  rw [q]
  apply i.of_out_eq
  have u : ((ptAny (𝔸 := 𝔸) addr).wk (A := .unit)).fam γ = ptAnyF l := by subst l; rfl
  simp only [havocked, RTm.den_havoc, u, Model.havocT, Tree.bind_assoc]
  have s := Tree.supports_op (supp_supports (𝔸 := 𝔸) (inhaleA .unit (ptAnyF l)))
  have b := Tree.supports_bind s (d := fun _ => (region 𝔸).den γ)
    (fun π i _ => (region 𝔸).supports_den γ π i)
  rw [← Finset.coe_union] at b
  exact out_op_bind_uniq equiv invent (fun π a _ => b π a) ex

end
end SSA.DeadStorePremise.Proofs
