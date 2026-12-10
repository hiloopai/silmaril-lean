module

public import Silmaril.Logic.Lem.Datatype.Source.Groups.Defs

public section

namespace Silmaril.Logic.Lem.Datatype.Source.Proofs
open Core
variable {path : Elaboration.Key} {E E' : Env} {ds : List Surface.TypeDef} {dss : Decls}

private theorem heads (d : DeclaresAll path E ds E') : E.heads ⊆ E'.heads := by
  induction d with
  | nil => exact fun _ h => h
  | cons first _ ih =>
    intro c hc
    apply ih
    cases first <;> simp_all [Env.external, Env.bind]

theorem agrees (gs : Groups path E dss) (I : TypeModel) : Agrees E.heads (gs.install I) I := by
  induction gs generalizing I with
  | nil => exact fun _ _ => rfl
  | cons b rest ih =>
    intro c hc
    have mem := heads b.declared hc
    exact (ih (b.checked.install I) c (List.mem_append_right _ mem)).trans
      (b.checked.agrees I c mem)

theorem realizes (gs : Groups path E dss) (I : TypeModel) : gs.Realizes (gs.install I) := by
  induction gs generalizing I with
  | nil => trivial
  | cons b rest ih =>
    have same := agrees rest (b.checked.install I)
    refine ⟨(b.checked.realizes I).congr ?_ ?_, ih _⟩
    · exact fun c hc => same c (List.mem_append_right _ hc)
    · exact fun i => same _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem reduct {I : TypeModel} {F : Fragment} (gs : Groups path E dss)
    (h : gs.Realizes I) (M : @Model I F) : (gs.model h M).reduct gs.embedding = M := by
  induction gs with
  | nil => rfl
  | cons b rest ih => exact ih h.2

end Silmaril.Logic.Lem.Datatype.Source.Proofs
