module

public import Silmaril.Logic.Lem.Directives.Linker.Output.Check
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Output.Proofs
open Elaboration
variable {h : History} {k : Key} {text : String}

private def message (k : Key) : Subject × Admin → Option String
  | (⟨.function, key⟩, .message msg) => if k = key then some msg else none
  | _ => none

private theorem message_some (row : Subject × Admin) :
    message k row = some text ↔ row = (⟨.function, k⟩, .message text) := by
  obtain ⟨⟨kind, x⟩, op⟩ := row
  cases kind <;> cases op <;> simp [message, eq_comm]

private theorem read_message :
    (read h ⟨.function, k⟩).message = h.findSome? (message k) := by
  induction h with
  | nil => rfl
  | cons row h ih =>
    obtain ⟨⟨kind, x⟩, op⟩ := row
    have filter : ((⟨kind, x⟩ : Subject) == ⟨.function, k⟩) = ((kind == .function) && (x == k)) := rfl
    unfold read latest forSubject at ih ⊢
    simp only [List.filterMap_cons, List.findSome?_cons, filter]
    cases kind <;> try exact ih
    case function =>
      by_cases same : k = x
      · subst x
        have sameKind : (Surface.Component.function == .function) = true := rfl
        cases op <;> simp [message, sameKind] <;> exact ih
      · cases op <;> simp [message, same, Ne.symm same] <;> exact ih

theorem message_iff : (read h ⟨.function, k⟩).message = some text ↔ LastMessage h k text := by
  rw [read_message, List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨a, row, b, hist, hit, miss⟩
    cases (message_some row).mp hit
    refine ⟨a, b, hist, fun y mem => ?_⟩
    simpa [message] using miss _ mem
  · rintro ⟨a, b, hist, newest⟩
    refine ⟨a, _, b, hist, (message_some _).mpr rfl, fun row mem => ?_⟩
    cases found : message k row with
    | none => rfl
    | some y => exact (newest y ((message_some row).mp found ▸ mem)).elim

theorem warning_iff {used : List Key} :
    (k, text) ∈ warnings h used ↔ k ∈ used ∧ LastMessage h k text := by
  simp [warnings, List.mem_filterMap, List.mem_eraseDups, message_iff]

end Silmaril.Logic.Lem.Directives.Linker.Output.Proofs
