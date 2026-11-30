module

public import Silmaril.Semantics.FunctionBag.Graph.Defs
import Mathlib.Data.List.Nodup
import Silmaril.Semantics.FunctionBag.Thms

public section
namespace Silmaril.Semantics.FunctionBag.Proofs

variable {ABI Effect Place : Type} {s : Shape ABI Effect} {policy : LinkPolicy ABI Effect Place}

theorem flatten_callImport_iff [DecidableEq ABI] [DecidableEq Effect] (w : LinkWitness s policy)
    (port : CallComponent.Import FunctionId Nat) :
    w.flatten.CallImport port ↔ s.CallImport port ∧ w.resolve port.name = none := by
  constructor
  · rintro ⟨i, retained, rfl⟩
    obtain ⟨listed, unresolved⟩ := (w.remaining_iff i).mp retained
    exact ⟨⟨i, listed, rfl⟩, unresolved⟩
  · rintro ⟨⟨i, listed, rfl⟩, unresolved⟩
    exact ⟨i, (w.remaining_iff i).mpr ⟨listed, unresolved⟩, rfl⟩

theorem flatten_callAdmitted_iff [DecidableEq ABI] [DecidableEq Effect] (w : LinkWitness s policy)
    (valid : s.Valid) (key : SiteKey) (target : FunctionId) :
    w.flatten.CallAdmitted key target ↔ s.CallAdmitted key target := by
  constructor
  · rintro (wire | ⟨i, hi, origin, bound⟩)
    · rcases List.mem_append.mp wire with old | added
      · exact .inl old
      · obtain ⟨b, hb, eq⟩ := List.mem_map.mp added
        have compatible := w.checked.2 b hb
        exact .inr ⟨b.required, compatible.1, congrArg Wire.key eq,
          .inl (compatible.2.2.1.trans (congrArg (some ∘ Wire.target) eq))⟩
    · exact .inr ⟨i, ((w.remaining_iff i).mp hi).1, origin, bound⟩
  · rintro (wire | ⟨i, hi, origin, bound⟩)
    · exact .inl (List.mem_append_left _ wire)
    · cases resolved : w.resolve i.cut.name with
      | none => exact .inr ⟨i, (w.remaining_iff i).mpr ⟨hi, resolved⟩, origin, bound⟩
      | some b =>
        have hb := List.mem_of_find?_eq_some resolved
        have compatible := w.checked.2 b hb
        have name : b.required.cut.name = i.cut.name := by simpa using List.find?_some resolved
        have same := List.inj_on_of_nodup_map valid.2.1 compatible.1 hi name
        have exactTarget : b.required.cut.target = some b.offered.cut.target := compatible.2.2.1
        have offered : b.offered.cut.target = target := by
          rw [← same, exactTarget] at bound
          simpa using bound
        have wireEq : b.wire = ⟨key.1, key.2, target⟩ := by
          simp [Binding.wire, same, origin, offered]
        exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, wireEq⟩))

theorem restrict_callAdmitted_iff {cut : RestrictionPorts ABI Effect} {keep : FunctionId → Bool}
    (checked : cut.Valid s keep) (key : SiteKey) (target : FunctionId) :
    (s.restrict keep cut).CallAdmitted key target ↔
      keep key.1 = true ∧ s.CallAdmitted key target := by
  constructor
  · rintro (wire | ⟨i, hi, origin, bound⟩)
    · obtain ⟨listed, retained⟩ := List.mem_filter.mp wire
      exact ⟨(Bool.and_eq_true_iff.mp retained).1, .inl listed⟩
    · rcases List.mem_append.mp hi with old | added
      · obtain ⟨listed, retained⟩ := List.mem_filter.mp old
        exact ⟨origin ▸ retained, .inr ⟨i, listed, origin, bound⟩⟩
      · obtain ⟨f, eq, wire, kept, _⟩ :=
          (checked.imports_exact key i.cut.target).mp ⟨i, added, origin, rfl⟩
        have same : f = target := by rw [eq] at bound; simpa using bound
        exact ⟨kept, .inl (same ▸ wire)⟩
  · rintro ⟨kept, wire | ⟨i, hi, origin, bound⟩⟩
    · cases retained : keep target with
      | false =>
        obtain ⟨i, hi, origin, exactTarget⟩ :=
          (checked.imports_exact key (some target)).mpr ⟨target, rfl, wire, kept, retained⟩
        exact .inr ⟨i, List.mem_append_right _ hi, origin, .inl exactTarget⟩
      | true => exact .inl (List.mem_filter.mpr ⟨wire, Bool.and_eq_true_iff.mpr ⟨kept, retained⟩⟩)
    · exact .inr ⟨i, List.mem_append_left _ (List.mem_filter.mpr ⟨hi, origin.symm ▸ kept⟩),
        origin, bound⟩

end Silmaril.Semantics.FunctionBag.Proofs
