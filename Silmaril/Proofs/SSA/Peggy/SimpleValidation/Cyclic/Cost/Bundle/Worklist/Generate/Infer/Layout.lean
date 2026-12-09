module

public import Silmaril.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Infer.Defs

public section

namespace Silmaril.Proofs.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Infer

open Silmaril.SSA.PEG
open Silmaril.SSA.Peggy.EPEG (Classes)
open Silmaril.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate
open Silmaril.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Infer

universe u v

variable {Data : Type u} {P : InstructionSet.{u,v} Data}
variable {params rest : List (Ty Data)} {result : Ty Data} {n : Nat}
variable {g : Graph P params (result :: rest) n 1}
variable {body rows : List (Fin n)} {leaf : Fin n} {site : Use g}

theorem mem_uses :
    site ∈ uses g body leaf ↔ site.1 ∈ body ∧ ((g.node site.1).arg site.2).id = leaf := by
  simp only [uses, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨row, live, port, _, hit⟩
    split at hit
    · rename_i same
      cases hit
      exact ⟨live, same⟩
    · cases hit
  · rintro ⟨live, same⟩
    exact ⟨site.1, live, site.2, List.mem_finRange _, by simp [same]⟩

private theorem cast_slot_val {a b : Fin n} (same : a = b) (slot : Fin (g.node a).inputs.length) :
    (same ▸ slot : Fin (g.node b).inputs.length).val = slot.val := by
  cases same
  rfl

theorem duplicateAt_spec {layout : Multi.Layout g}
    (found : duplicateAt g rows leaf site = some layout) :
    layout.size = rows.length + 1 ∧ List.ofFn layout.rep = rows ++ [leaf] ∧
      ∃ port : layout.Port, layout.vary = [port] ∧ layout.rep port.1 = site.1 ∧
        port.2.val = site.2.val := by
  unfold duplicateAt at found
  obtain ⟨i, _, chosen⟩ := List.exists_of_findSome?_eq_some found
  split at chosen
  · rename_i same
    cases chosen
    refine ⟨by simp [shared], ?_, ⟨⟨i, same.symm ▸ site.2⟩, rfl, same, ?_⟩⟩
    · exact List.ofFn_getElem
    · exact cast_slot_val same.symm site.2
  · cases chosen

theorem duplicateAt_exists (retained : site.1 ∈ rows) :
    ∃ layout, duplicateAt g rows leaf site = some layout := by
  obtain ⟨i, same⟩ := List.mem_iff_get.mp (List.mem_append_left [leaf] retained)
  apply Option.isSome_iff_exists.mp
  unfold duplicateAt
  rw [List.findSome?_isSome_iff]
  change (rows ++ [leaf])[i.val] = site.1 at same
  exact ⟨i, List.mem_finRange i, by simp [shared, same]⟩

variable [DecidableEq Data]
variable {classes : Classes n} {layout : Multi.Layout g} {prior : List (Fin n)}

theorem copyAt_iff : copyAt classes rows prior leaf site = some layout ↔
    duplicateAt g rows leaf site = some layout ∧ site.1 ≠ leaf ∧
      dependenciesReady classes layout prior leaf = true := by
  simp only [copyAt, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨_, hit, ready, rfl⟩
    exact ⟨hit, ready⟩
  · intro ⟨hit, ready⟩
    exact ⟨layout, hit, ready, rfl⟩

theorem copyOperand_resolves (copied : copyAt classes rows prior leaf site = some layout)
    {assignment : List layout.Binding} (valid : Multi.ValidAssignment classes layout assignment)
    {i : Fin layout.size} (rep : layout.rep i = leaf)
    (slot : Fin (g.node (layout.rep i)).inputs.length) :
    let required := (g.node (layout.rep i)).arg slot
    ∃ ref, Multi.resolve classes layout assignment i slot.val required = some ref ∧
      layout.rep ref.id = required.id ∧ required.id ∈ prior := by
  obtain ⟨found, apart, ready⟩ := copyAt_iff.mp copied
  obtain ⟨_, _, port, vary, consumer, _⟩ := duplicateAt_spec found
  have defaults : Multi.addressAt layout assignment i slot.val = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro binding listed
    have key : binding.1 = port := by
      have present := List.mem_map_of_mem (f := Prod.fst) listed
      rw [valid.2.1, vary, List.mem_singleton] at present
      exact present
    have different : i ≠ binding.1.1 := by
      rw [key]
      intro same
      exact apart (consumer.symm.trans (congrArg layout.rep same.symm |>.trans rep))
    simp [different]
  let required := (g.node (layout.rep i)).arg slot
  have checks := List.all_eq_true.mp (show dependenciesReady classes layout prior (layout.rep i) = true from
    rep.symm ▸ ready) slot (List.mem_finRange slot)
  change (prior.contains required.id &&
    ((bindFirst classes layout.skeleton required).map fun ref => layout.rep ref.id) == some required.id) = true
    at checks
  have ⟨inScope, exactAddr⟩ := Bool.and_eq_true_iff.mp checks
  cases hit : bindFirst classes layout.skeleton required with
  | none => simp [hit] at exactAddr
  | some ref =>
    refine ⟨ref, ?_, ?_, List.contains_iff_mem.mp inScope⟩
    · rw [Multi.resolve, defaults]
      exact hit
    · simpa [hit] using exactAddr

end Silmaril.Proofs.SSA.Peggy.SimpleValidation.Cyclic.Cost.Bundle.Worklist.Generate.Infer
