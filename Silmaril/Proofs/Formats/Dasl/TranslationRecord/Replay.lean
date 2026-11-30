module

public import Silmaril.Formats.Dasl.TranslationRecord.Codec

public section

namespace Silmaril.Proofs.Formats.Dasl.TranslationRecord

open Silmaril.Formats.Dasl.TranslationRecord

theorem within {c : BodyChecker} {m : Manifest} {r : Record} {s : Semantics c}
    (syntaxOk : Syntactic c m r) (soundRows : s.Sound) (model : s.Model)
    (binding : s.Binding r) (memory : s.MemoryReady) :
    Relation.Included (s.Offers r) (s.Ceiling r.provenance) := by
  intro decl _ target offer
  obtain ⟨required, found, resolved⟩ := offer
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp found
  have ready := syntaxOk.ready member
  have relates := ready.2.2
  unfold BodyChecker.Matches at relates
  rw [resolved] at relates
  exact ⟨binding row member, soundRows _ _ _ ready.1 model (binding row member) (memory _ required) relates⟩

theorem sound {c : BodyChecker} {m : Manifest} {r : Record} {s : Semantics c}
    (syntaxOk : Syntactic c m r) (soundRows : s.Sound) (model : s.Model)
    (binding : s.Binding r) (coverage : s.Coverage r) (memory : s.MemoryReady) :
    s.Valid r := by
  refine ⟨model, ?_⟩
  intro decl required
  have found := coverage decl required
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp found
  have matching := (syntaxOk.ready member).2.2
  unfold BodyChecker.Matches at matching
  cases hit : c.resolve row.decl.kind row.decl.targetRef with
  | none => simp [hit] at matching
  | some target =>
    exact ⟨target, rfl, within syntaxOk soundRows model binding memory (a := ()) ⟨required, found, hit⟩⟩

end Silmaril.Proofs.Formats.Dasl.TranslationRecord
