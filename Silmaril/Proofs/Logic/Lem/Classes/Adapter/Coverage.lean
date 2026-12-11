module

public import Silmaril.Logic.Lem.Classes.Adapter.Coverage
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Elaboration (World Rules Key DevelopmentWith InSources)

variable {r : Rules} {D : Core.TypeModel} {inputs : List Surface.File}

theorem reached {v : World} {s d p} (hr : v.rules = some r)
    (only : Governed r d.val) (h : Elaboration.Installed v s d p) : Reached r.target v s d p := by
  obtain ⟨w, i, f, _⟩ := h
  obtain ⟨q, hq, hj⟩ := i.justified
  have eq := Option.some.inj (hq.symm.trans ((i.extension.comp f).rules_eq.symm.trans hr))
  subst q
  refine ⟨w, i.world, f, ?_, f.runtime_reduct, fun _ _ hk => f.lookup hk⟩
  rcases hj with h | ⟨cs, h, hc⟩
  · exact .inl (only.1 _ _ _ _ _ h)
  · exact .inr ⟨cs, only.2 _ _ _ _ _ _ h, hc⟩

private theorem plain {ns ty sig} (h : Elaboration.SpecifiesIn ns ty sig) :
    Source.predicates ty = [] := by
  have := h.1
  cases ty with
  | mk quant body =>
    cases quant with
    | none => rfl
    | some q =>
      cases q with
      | mk ps cs rs =>
        cases cs with
        | nil => rfl
        | cons => cases this

theorem declared (b : DevelopmentWith r D inputs) {k d} (only : Governed r d)
    (required : Required d) (h : InSources inputs k d) : Declared r.target b.world k d := by
  have ha : Elaboration.Adapted b.world k d := by
    cases required with
    | cls | inst => exact b.adapted h rfl rfl
    | spec ne =>
      rcases b.specified h with ⟨_, _, _, hs, _⟩ | ok
      · exact (ne (plain hs)).elim
      · exact ok
  obtain ⟨s, span, p, path, valid, hj⟩ := ha
  exact ⟨s, span, p, path, valid, reached b.files.extension.rules_eq only hj⟩

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
