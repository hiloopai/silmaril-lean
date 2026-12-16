module

public import Silmaril.Proofs.SSA.DeadStorePremise.Havoc

/-! Recover both framed typings and separate the two equations by the right exit. -/

@[expose] public section
namespace SSA.DeadStorePremise.Proofs

open Nom Ref SepAlg Machine SSA.Std
open scoped Pointwise
noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {γ : (model 𝔸).env Context} {v : Val 𝔸} {w : Heap 𝔸} {l : 𝔸}

theorem second_iff : Res.mk ∅ (second, w) ∈ results v w ↔ v = .num 0 := by
  constructor
  · rintro ⟨x, h, j⟩
    have k := congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty j).1
    rcases h with rfl | h
    · cases k
    · exact h
  · exact fun h => ⟨second, .inr h, rfl⟩

theorem lost_exit (hl : (model 𝔸).val addr γ = l) (h : w.val l = some (.num 0)) :
    (model 𝔸).M.ExitsTo ((region 𝔸).den γ) w (Res.mk ∅ (second, w)) ∧
    (model 𝔸).M.ExitsTo ((havocked 𝔸).den γ) w (Res.mk ∅ (second, w)) ∧
    ¬ (model 𝔸).M.ExitsTo ((written 𝔸).den γ) w (Res.mk ∅ (second, w)) := by
  have a := region_out hl h
  have b := havocked_out hl h
  have c := written_out hl (Heap.mem_dom_of_eq_some h)
  rw [set_eq_self h] at a b c
  exact ⟨(a.2.2 _).mpr (second_iff.mpr rfl), (b.2.2 _).mpr (second_iff.mpr rfl),
    fun j => by have k := second_iff.mp ((c.2.2 _).mp j); cases k⟩

theorem havoc_iff (hl : (model 𝔸).val addr γ = l) (h : w.val l = some v) :
    (model 𝔸).M.out ((region 𝔸).den γ) w = (model 𝔸).M.out ((havocked 𝔸).den γ) w ↔
      v = .num 0 := by
  have a := region_out hl h
  have b := havocked_out hl h
  constructor
  · intro j
    have r := b.of_out_eq j
    exact second_iff.mp ((a.2.2 _).mp ((r.2.2 _).mpr (second_iff.mpr rfl)))
  · rintro rfl
    exact a.out_eq b

private theorem post (γ : (model 𝔸).env Context) (x : Bit) :
    (x, Heap.single ((model 𝔸).val addr γ) (.num 0)) ∈ (exits 𝔸).post γ := by
  rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
    change Heap.single _ (.num 0) = Heap.single _ ((model 𝔸).val (numT 0) γ) <;>
    rw [val_numT]

private theorem typed {r : RTm (model 𝔸) Context Labels .reg}
    (h : ∀ γ l w v, (model 𝔸).val addr γ = l → w.val l = some v →
      ∃ u, (model 𝔸).M.OutIs (r.den γ) w (results u (w.set l (.num 0)))) :
    TypReg (exits 𝔸) r (ptAny addr) := by
  rintro γ _ ⟨v, rfl⟩ g w j
  let l := (model 𝔸).val addr γ
  obtain ⟨i, d, k, _⟩ := of_join_single (join_comm j)
  obtain ⟨_, a⟩ := h γ l w v rfl i
  refine ⟨a.1, fun B x t e => ?_⟩
  obtain ⟨y, _, b⟩ := (a.2.2 _).mp ⟨B, x, t, e, rfl⟩
  refine ⟨∅, y, Heap.single l (.num 0), w.set l (.num 0), b, Finset.disjoint_empty_left _,
    ⟨_, (exits 𝔸).supports_post γ, Finset.disjoint_empty_left _⟩, ?_, post γ y⟩
  rw [k, set_set]
  exact join_comm (Heap.join_single d _)

theorem typings :
    TypReg (exits 𝔸) (region 𝔸) (ptAny addr) ∧
    TypReg (exits 𝔸) (havocked 𝔸) (ptAny addr) ∧
    TypReg (exits 𝔸) (written 𝔸) (ptAny addr) :=
  ⟨typed fun _ _ _ _ p h => ⟨_, region_out p h⟩,
    typed fun _ _ _ _ p h => ⟨_, havocked_out p h⟩,
    typed fun _ _ _ _ p h => ⟨_, written_out p (Heap.mem_dom_of_eq_some h)⟩⟩

theorem old_premise : EqReg (exits 𝔸) (region 𝔸) (havocked 𝔸) (cell 𝔸 0) := by
  have inc : (cell 𝔸 0).Entails (ptAny addr) := fun _ _ h => ⟨_, h⟩
  obtain ⟨a, b, _⟩ := typings (𝔸 := 𝔸)
  refine ⟨(validReg_none_iff.mpr a).conseq inc, (validReg_none_iff.mpr b).conseq inc, ?_⟩
  rintro γ _ rfl _ _ j
  have h := (of_join_single (join_comm j)).1
  exact (havoc_iff rfl h).mpr (val_numT 0 γ)

end
end SSA.DeadStorePremise.Proofs
