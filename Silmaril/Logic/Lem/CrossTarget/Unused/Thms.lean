module

public import Silmaril.Logic.Lem.CrossTarget.Defs

/-! # Checked original source terms with no executable identity -/

public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration
variable {ss : Sources} {h : Spine .hol ss} {i : Spine .isabelle ss}

/-- The joint signature check itself requires a typed source witness
whenever neither selected world has an implementation. -/
theorem Spine.SelectionChecks.unused {manual s} (ok : Spine.SelectionChecks h i manual)
    (row : s ∈ h.rows i) (body : s.body) (hol : profile h.world s.key = none) (isa : profile i.world s.key = none) :
    (Unused.atRow? h i s).isSome := by
  simpa [hol, isa] using (ok.typed s row).known body

namespace Unused
variable {t : Surface.Target} {d : Spine t ss} {path l x rhs ts b}

/-- Neither lookup channel can supply this name. -/
theorem Body.unavailable (a : Body d path x l rhs) :
    d.world.lookup (path ++ [x]) = none ∧ d.world.familyAt (path ++ [x]) = none := by
  simpa [World.vacant] using a.absent.2

/-- Recover the whole original binding at both checked scopes. -/
theorem Pair.atSource (p : Pair h i path l ts b)
    (src : (path, ⟨l, .value (.plain ts b)⟩) ∈ declarations h.source.inputs) :
    p.hol.site.scope.remaining.head? = some ⟨l, .value (.plain ts b)⟩ ∧
    p.isa.site.scope.remaining.head? = some ⟨l, .value (.plain ts b)⟩ := by
  have inputs := Except.ok.inj (h.source.parsed.symm.trans i.source.parsed)
  exact ⟨p.hol.site.atSource src, p.isa.site.atSource (inputs ▸ src)⟩

theorem Pair.type (p : Pair h i path l ts b) : p.hol.checked.sig.scheme = p.isa.checked.sig.scheme :=
  congrArg Shape.Binding.scheme p.shape

/-- The checked term can be transported without installing the name. -/
theorem Body.stable (a : Body d path x l rhs) :
    ∃ e : Extension a.site.world d.world, ∀ δ,
      @Core.Term.value _ a.site.world.types _ _ (d.world.runtimeAt e.types_eq) (a.checked.body.term.map e.hom) δ =
      @Core.Term.value _ a.site.world.types _ _ a.site.world.runtime a.checked.body.term δ := by
  obtain ⟨e⟩ := a.site.extensions.2
  exact ⟨e, fun δ => by simp only [Core.Term.value, Core.Term.eval_map, e.runtime_reduct]⟩

end Unused
end Silmaril.Logic.Lem.CrossTarget
