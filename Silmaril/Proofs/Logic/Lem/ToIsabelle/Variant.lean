module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Defs

namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Proofs

open Datatype.Adapter Elaboration

private theorem occurs {d : Surface.Decl} {ds : List Surface.Decl} (mem : d ∈ ds) (k : Key) :
    Occurs d.val k ds k := by
  induction ds with
  | nil => cases mem
  | cons _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head
    · exact .tail (ih mem)

public theorem exported {ss} (d : Standard.Linked .isabelle ss) (g : Schema)
    (src : d.source.inputs.any (declares g)) (ordinary : g.header.modulePath ≠ ["Machine_word"])
    (unique : Unique d.prepared.groups g) : Exported d.development.world g := by
  obtain ⟨f, mem, ok⟩ := List.any_eq_true.mp src
  simp only [declares, Bool.and_eq_true] at ok
  obtain ⟨path, atFile⟩ := ok
  rcases modName : moduleName f with _ | m <;> rw [modName] at path
  · cases path
  change (g.header.modulePath == [m]) = true at path
  obtain ⟨⟨l, node⟩, atDecl, name⟩ := List.any_eq_true.mp atFile
  dsimp only at name
  split at name
  next x ps r cs =>
    have orig : InSources d.source.inputs g.header.modulePath (.types [⟨x, ps, r, .variant cs⟩]) :=
      ⟨f, mem, m, modName, (eq_of_beq path).symm ▸ occurs atDecl [m]⟩
    obtain ⟨s, k, a, _, h, exp⟩ := d.datatypes orig
      (by intro y c eq decl; cases List.singleton_inj.mp eq; cases decl)
      (fun eq => (ordinary eq).elim)
    have hit : schema a.batch = g := a.same.trans (unique a.family a.allocated
      (by rw [← a.same]; exact k)
      (by rw [← a.same]; exact (eq_of_beq name).symm))
    exact hit ▸ (show Exported _ (schema a.batch) from ⟨h, exp⟩)
  next => cases name

end Silmaril.Logic.Lem.ToIsabelle.Variant.Proofs
