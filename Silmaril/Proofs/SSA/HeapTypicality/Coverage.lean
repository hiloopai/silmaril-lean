module

public import Silmaril.SSA.HeapTypicality.Reserved.Defs
import Silmaril.SSA.AssertionCompleteness.Thms
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-! A logical cell covers every nonempty standard state, but cannot cover a reserved cell. -/

public section

namespace SSA.HeapTypicality.Reserved.Proofs

open Nom Ref SepAlg SSA.Std
open Silmaril.SSA.AssertionCompleteness (jumps_iff)

variable {Γ : Ctx sig}

theorem covers (γ : (model ℕ).env Γ) (w : Heap ℕ) : w ∈ (covered false).sat γ := by
  rcases Finset.eq_empty_or_nonempty w.dom with h | ⟨l, hl⟩
  · left
    apply Heap.ext_val
    funext a
    exact not_not.mp (mt (w.hdom a).mpr (by simp [h]))
  · obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.mp ((w.hdom l).mp hl)
    exact .inr ⟨l, v, _, _, rfl, trivial, join_comm (join_erase_single e)⟩

theorem uncovered (γ : (models true).model.env Γ) (l : ℕ) :
    Heap.single l (.num 0) ∉ (covered true).sat γ := by
  rintro (h | ⟨a, v, _, g, rfl, _, hj⟩)
  · have e := congrArg (fun w : Heap ℕ => w.val l) h
    rw [single_val_self] at e
    cases e
  · have e := (of_join_single (join_comm hj)).1
    change _ = some (encode v) at e
    rw [Heap.single_val] at e
    split at e
    · cases v <;> cases e
    · cases e

theorem not_typical : ¬ Reserved.language.Typical false := by
  let x : Tm sig .pure [.base .val] (.base .val) := .var .z
  let z : Tm sig .pure [.base .val] (.base .val) := .pop (S := sig) (.num 0) .unit
  let r : Reg sig [.base .val] (.arr (.base .val)) := .app .stoup x
  let s : Reg sig [.base .val] (.arr (.base .val)) := .app .stoup z
  intro h
  have hv : Reserved.language.Valid false () r s x := by
    apply jumps_iff.mpr
    refine ⟨fun _ _ _ => trivial, ?_⟩
    rintro γ ⟨w, he | hn⟩
    · exact he
    · exact (hn (covers γ w)).elim
  have ht := jumps_iff.mp (h () r s x hv true)
  let γ : (models true).model.env [.base .val] := (PUnit.unit, Val.num 1)
  have e := ht.2 γ ⟨Heap.single 0 (.num 0), .inr (uncovered γ 0)⟩
  change (models true).model.val x γ = (models true).model.val z γ at e
  simp only [x, z, Model.val, Model.var] at e
  cases e

end SSA.HeapTypicality.Reserved.Proofs
