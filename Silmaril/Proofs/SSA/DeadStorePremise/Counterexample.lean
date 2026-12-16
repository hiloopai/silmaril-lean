module

public import Silmaril.Proofs.SSA.DeadStorePremise.Equation
public import Silmaril.SSA.Krishnaswami.Ref.Axiom.Thms

/-! Counterexample to the withdrawn rule, also for every inhabited frame. -/

@[expose] public section
namespace SSA.DeadStorePremise.Proofs

open Nom Ref SepAlg Machine SSA.Std
open scoped Pointwise
noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {γ : (model 𝔸).env Context} {v : Val 𝔸} {w : Heap 𝔸} {l : 𝔸}

theorem store_iff (hl : (model 𝔸).val addr γ = l) (h : w.val l = some v) :
    (model 𝔸).M.out ((written 𝔸).den γ) w = (model 𝔸).M.out ((region 𝔸).den γ) w ↔
      v ≠ .num 0 := by
  have a := region_out hl h
  have b := written_out hl (Heap.mem_dom_of_eq_some h)
  constructor
  · rintro j rfl
    have r := a.of_out_eq j
    have k := second_iff.mp ((b.2.2 _).mp ((r.2.2 _).mpr (second_iff.mpr rfl)))
    cases k
  · intro i
    have j : (Val.num 1 : Val 𝔸) ≠ .num 0 := by intro k; cases k
    exact (b.congr (by simp only [results, i, j])).out_eq a

theorem counterexample :
    (cell 𝔸 0).Entails ((ptAny addr).star .top) ∧
    EqReg (exits 𝔸) (region 𝔸) (havocked 𝔸) (cell 𝔸 0) ∧
    TypReg (exits 𝔸) (written 𝔸) (cell 𝔸 0) ∧
    ¬ EqReg (exits 𝔸) (written 𝔸) (region 𝔸) (cell 𝔸 0) := by
  have inc : (cell 𝔸 0).Entails (ptAny addr) := fun _ _ h => ⟨_, h⟩
  refine ⟨fun γ w h => ⟨w, emp, inc γ h, trivial, join_emp w⟩, old_premise,
    validReg_none_iff.mp ((validReg_none_iff.mpr typings.2.2).conseq inc), ?_⟩
  intro e
  let γ : (model 𝔸).env Context := (PUnit.unit, Classical.arbitrary 𝔸)
  let l := (model 𝔸).val addr γ
  let w := Heap.single l (.num 0)
  have t : w ∈ (cell 𝔸 0).sat γ := by
    change w = Heap.single l ((model 𝔸).val (numT 0) γ)
    rw [val_numT]
  exact (store_iff (γ := γ) rfl (single_val_self l _)).mp
    (e.2.2 γ w t emp w (join_emp w)) rfl

theorem framed (F : Assn (model 𝔸) Context)
    (live : ∃ γ w, w ∈ ((cell 𝔸 0).star F).sat γ) :
    ((cell 𝔸 0).star F).Entails ((ptAny addr).star .top) ∧
    EqReg ((exits 𝔸).star F) (region 𝔸) (havocked 𝔸) ((cell 𝔸 0).star F) ∧
    TypReg ((exits 𝔸).star F) (written 𝔸) ((cell 𝔸 0).star F) ∧
    ¬ AgreeReg (written 𝔸) (region 𝔸) ((cell 𝔸 0).star F) ∧
    ¬ AgreeReg (region 𝔸) (havocked 𝔸) ((ptAny addr).star F) := by
  obtain ⟨γ, w, hw⟩ := live
  obtain ⟨_, g, rfl, hg, j⟩ := show ∃ p g, p ∈ (cell 𝔸 0).sat γ ∧
    g ∈ F.sat γ ∧ Join p g w from hw
  let l := (model 𝔸).val addr γ
  obtain ⟨i, d, _⟩ := of_join_single (join_comm j)
  refine ⟨?_, old_premise.frame Heap.w1 F,
    validReg_none_iff.mp ((validReg_none_iff.mpr counterexample.2.2.1).frame Heap.w1 F), ?_, ?_⟩
  · rintro _ _ ⟨p, f, h, _, k⟩
    exact ⟨p, f, ⟨_, h⟩, trivial, k⟩
  · intro e
    exact (store_iff rfl i).mp (e γ w hw emp w (join_emp w)) (val_numT 0 γ)
  · intro e
    let t := g.set l (.num 1)
    have h : t ∈ ((ptAny addr).star F).sat γ :=
      ⟨_, g, ⟨_, rfl⟩, hg, join_comm (Heap.join_single d _)⟩
    have a : t.val l = some (.num 1) := by simp [t, Heap.set_val]
    have k := (havoc_iff rfl a).mp (e γ t h emp t (join_emp t))
    cases k

end
end SSA.DeadStorePremise.Proofs
