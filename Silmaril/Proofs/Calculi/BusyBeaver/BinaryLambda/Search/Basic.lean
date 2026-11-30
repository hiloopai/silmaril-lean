module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Search.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Thms

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

public theorem haltingSearch_dom (word : List Bool) : (haltingSearch word).Dom ↔ WordHalts word := by
  rw [haltingSearch, Nat.rfind_dom (p := fun i => Part.some (checkCertificate word i))]
  constructor
  · rintro ⟨index, h, _⟩
    exact checkCertificate_sound (index := index) (Part.mem_some_iff.mp h).symm
  · intro halted
    obtain ⟨index, h⟩ := checkCertificate_complete halted
    exact ⟨index, Part.mem_some_iff.mpr h.symm, fun _ => trivial⟩

namespace Search

open BinaryLambda.Search

variable {α : Type*} {left right : α → Nat → Bool}

public theorem partrec_dovetail [Primcodable α] (hl : Computable₂ left) (hr : Computable₂ right) :
    Partrec (dovetail left right) := by
  apply Partrec.rfindOpt
  have result (side : Bool) : Primrec (fun p : α × Nat => some (side, p.2)) :=
    Primrec.option_some.comp ((Primrec.const side).pair Primrec.snd)
  have h := hl.cond (result false).to_comp (hr.cond (result true).to_comp (Computable.const none))
  exact h.of_eq fun p => by simp [dovetailStage, Bool.cond_eq_ite]

private theorem stage_isSome (input : α) (index : Nat) :
    (dovetailStage left right input index).isSome ↔
      left input index = true ∨ right input index = true := by
  by_cases hl : left input index = true <;> by_cases hr : right input index = true <;>
    simp [dovetailStage, hl, hr]

private theorem stage_result {input : α} {side : Bool} {index stage : Nat}
    (h : (side, index) ∈ dovetailStage left right input stage) :
    index = stage ∧ (if side then right else left) input index = true := by
  rw [Option.mem_def] at h
  by_cases hl : left input stage = true
  · simp [dovetailStage, hl] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hl⟩
  · by_cases hr : right input stage = true
    · simp [dovetailStage, hl, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hr⟩
    · simp [dovetailStage, hl, hr] at h

public theorem dovetail_dom (input : α) :
    (dovetail left right input).Dom ↔ (∃ i, left input i = true) ∨ (∃ i, right input i = true) := by
  simp only [dovetail, Nat.rfindOpt_dom, Option.mem_def, ← Option.isSome_iff_exists,
    stage_isSome, exists_or]

public theorem dovetail_result {input : α} {side : Bool} {index : Nat}
    (h : (side, index) ∈ dovetail left right input) :
    (if side then right else left) input index = true := by
  obtain ⟨_, hs⟩ := Nat.rfindOpt_spec h
  exact (stage_result hs).2

public theorem dovetail_result_le {input : α} {bound : Nat}
    (h : left input bound = true ∨ right input bound = true) :
    ∃ side index, (side, index) ∈ dovetail left right input ∧ index ≤ bound := by
  obtain ⟨stage, hstage, hle⟩ := Nat.rfind_min'
    (p := fun i => (dovetailStage left right input i).isSome) ((stage_isSome input bound).mpr h)
  have hs := (Part.mem_some_iff.mp (Nat.rfind_spec hstage)).symm
  obtain ⟨⟨side, index⟩, hresult⟩ := Option.isSome_iff_exists.mp hs
  have hmem : (side, index) ∈ dovetailStage left right input stage :=
    Option.mem_def.mpr hresult
  have hindex := (stage_result hmem).1
  exact ⟨side, index, Part.mem_bind_iff.mpr ⟨stage, hstage, Part.mem_coe.mpr hmem⟩, hindex ▸ hle⟩

end Search
end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
