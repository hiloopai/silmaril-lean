module

public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Thms
public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Check

public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform.Proofs
open Core Elaboration

theorem «alias» {t reg w fs} {b : Build t reg w fs} {k q : Key}
    (h : Certificate b k (.alias q)) {s} {x : w.frag.Const s} (found : w.lookup q = some ⟨s, x⟩) :
    ∃ y : Shallow.Value b k s, y.key = k ∧ y.apply = w.runtime s x := by
  obtain ⟨path, rhs, spec, eq⟩ := h
  cases spec with
  | «alias» i =>
    cases Option.some.inj (i.found.symm.trans found)
    refine ⟨⟨k, path, eq.symbol, eq.found⟩, rfl, eq.original.trans ?_⟩
    let _ := w.types
    funext δ
    exact eq_of_heq ((Ref.mk _ i.symbol Ty.param).eval_term i.ty.subst_id w.runtime δ _)

end Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform.Proofs
