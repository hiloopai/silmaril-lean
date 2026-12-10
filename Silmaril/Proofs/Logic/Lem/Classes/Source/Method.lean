module

public import Silmaril.Logic.Lem.Classes.Source.Defs

public section
namespace Silmaril.Logic.Lem.Classes.Proofs
open Source

theorem method_iff {ns : Elaboration.Namespace} {scope : Elaboration.Key} {d : Surface.DeclNode}
    (c : {c // ClassIn ns scope d c})
    (target : Surface.Target) (name : String) (i : c.val.Field) :
    method? c target name = some i ↔ ∀ j : c.val.Field, visible d target name j.val ↔ j = i := by
  let hits := (List.finRange c.val.methods.length).filter (fun i => visible d target name i.val)
  have hn : hits.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have he : method? c target name = some i ↔ hits = [i] := by
    unfold method?
    change (match (generalizing := false) hits with | [j] => some j | _ => none) = some i ↔ _
    rcases hits with _ | ⟨j, _ | ⟨k, rest⟩⟩ <;> simp
  rw [he, ← List.perm_singleton, List.perm_ext_iff_of_nodup hn (by simp)]
  simp [hits, Class.Field]

end Silmaril.Logic.Lem.Classes.Proofs
