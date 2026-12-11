module

public import Silmaril.Logic.Lem.CrossTarget.Defs

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Elaboration
variable {t : Surface.Target} {ss : Sources} {manual : Bool}

public theorem class_iff (d : Standard.Linked t ss) {k q} :
    (k, .value q) ∈ qualifications d ↔ q.needs ≠ [] ∧
      (.definition k q ∈ classNotes d ∨ ∃ ps, .specification k (ps, q) ∈ classNotes d) := by
  simp only [qualifications, Spine.qualifications, List.mem_append, List.mem_filterMap, List.mem_map]
  constructor
  · rintro (⟨n, hn, e⟩ | ⟨⟨_, _⟩, _, e⟩)
    · cases n <;> simp at e
      · obtain ⟨ne, rfl, rfl⟩ := e
        exact ⟨ne, .inr ⟨_, hn⟩⟩
      · obtain ⟨ne, rfl, rfl⟩ := e
        exact ⟨ne, .inl hn⟩
    · cases e
  · rintro ⟨ne, h | ⟨ps, h⟩⟩ <;> exact .inl ⟨_, h, by simp [ne]⟩

public theorem numeric_iff (d : Standard.Linked t ss) {k q} :
    (k, .family q) ∈ qualifications d ↔ (k, q) ∈ numericNotes d := by
  simp only [qualifications, Spine.qualifications, List.mem_append, List.mem_filterMap, List.mem_map]
  constructor
  · rintro (⟨n, _, e⟩ | ⟨⟨_, _⟩, h, e⟩)
    · cases n <;> simp at e
    · cases e
      exact h
  · exact fun h => .inr ⟨_, h, rfl⟩

private theorem mem {qs : List (Key × Qualification)} {k q} (h : qs.lookup k = some q) :
    (k, q) ∈ qs := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ (.head _)

public theorem retained (d : Linked ss manual) {k q}
    (h : (declared d.hol.development k).isSome) (i : (declared d.isa.development k).isSome) :
    ((k, q) ∈ qualifications d.hol ↔ (k, q) ∈ qualifications d.isa) ∧
    ((k, q) ∈ qualifications d.hol → declared d.hol.development k = some q.lower ∧
      declared d.isa.development k = some q.lower) := by
  have both := d.consistent.qualified (k, q)
  have fromH := fun m => both (List.mem_append_left _ m)
  have fromI := fun m => both (List.mem_append_right _ m)
  exact ⟨⟨fun m => mem ((fromH m).2 i).1, fun m => mem ((fromI m).1 h).1⟩,
    fun m => ⟨((fromH m).1 h).2, ((fromH m).2 i).2⟩⟩

public theorem shared_qualifications (d : Linked ss manual) {name}
    (x : Shared (world d.hol) (world d.isa) (exports d.hol) (exports d.isa) name) :
    (qualifications d.hol).lookup x.key = (qualifications d.isa).lookup x.key := by
  have h : (declared d.hol.development x.key).isSome := by rw [declared, x.left]; rfl
  have i : (declared d.isa.development x.key).isSome := by rw [declared, x.right]; rfl
  have eq (q) (m : (x.key, q) ∈ qualifications d.hol ++ qualifications d.isa) :=
    ((d.consistent.qualified _ m).1 h).1.trans ((d.consistent.qualified _ m).2 i).1.symm
  cases l : (qualifications d.hol).lookup x.key with
  | some q => exact l.symm.trans (eq q (List.mem_append_left _ (mem l)))
  | none =>
    cases r : (qualifications d.isa).lookup x.key with
    | none => rfl
    | some q => exact l.symm.trans ((eq q (List.mem_append_right _ (mem r))).trans r)

end Silmaril.Logic.Lem.CrossTarget.Proofs
