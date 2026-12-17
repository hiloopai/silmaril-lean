module

public import Silmaril.SSA.RunEffects.Heap.Defs
public import Silmaril.SSA.RunEffects.Acquire.Thms
public import Silmaril.SSA.RunEffects.Stoup.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/-! Silmaril proofs for the heap lock of Neel Krishnaswami's standard model.
The initial part generalizes his `n1Pre_sat` at a half share. -/

public noncomputable section

namespace SSA.RunEffects.Example

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open Nom SepAlg
open SSA.Std (SBase sigD16 half_pos' half_le_one)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

namespace Proofs

variable (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1)

theorem typed : Reg .part (after (A := A) x hx hx') takeLock (before x hx hx') (acquireFx x) := by
  let L := LTyR.arr .unit (held (A := A) x hx hx').wk Fx.one
  have jump : Reg .part L (.app .stoup .unit : CTm (thr A) context (Comp.all _) (.arr .unit) .reg)
      (held x hx hx') Fx.one := by
    exact (Lab.stoup (ξ := Comp.all _) L).app .unit
  have rule := Reg.acquireSeq (T := thr A) (ξ := Comp.all context) (v := .var .z) (R := lockR.wk) (m := 1) (O := ∅)
    (F := Assn.emp) (x := x) (hx := hx) (hx' := hx') SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 jump
  exact rule.subEff (Fx.le_iff.mpr fun π h => Fx.has_both.mpr ⟨h, Fx.has_one π⟩)

theorem before_mem (γ : (model A).env context) :
    (cellAt x hx hx' false (.var .z) lockR.wk γ, Obs.obs 1 ∅) ∈ (before x hx hx').sat γ := by
  unfold before
  rw [star_emp]
  exact ⟨(emp, Obs.obs 1 ∅), (_, Obs.none), ⟨rfl,rfl⟩, ⟨rfl,rfl,thr_precise _⟩,
    prod_join_iff.mpr ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩

theorem half_no_tag {δ : Fx} {π : Pred} (tag : δ.has π) :
    ¬ EffReg (after (A := A) (1/2) half_pos' half_le_one) takeLock
      (before (1/2) half_pos' half_le_one) δ := by
  intro eff
  obtain ⟨ℓ⟩ : Nonempty A := inferInstance
  let γ : (model A).env context := ((PUnit.unit, ℓ), ℓ)
  have h := (eff π tag γ _ (before_mem (1/2) half_pos' half_le_one γ)
    _ Finset.subset_union_left Finset.subset_union_right).1
  unfold takeLock at h
  rw [CTm.den_acquire] at h
  exact not_holds_half mt_not_blocked (thr_precise _) π h

end Proofs
end SSA.RunEffects.Example
