module

public import Silmaril.Logic.Lem.Library.Lists.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Elaboration.World.Thms

public section
namespace Silmaril.Logic.Lem.Library.Lists.Proofs
open Elaboration

variable {w v : World} {t dst : Surface.Target} {s : Scope} {p : Publication}
    {id : Surface.Path} {xs : List Surface.Name} {rhs : Surface.TermRep}

theorem repAt (h : Records t w.frame s (.directive (.termRep dst .function id xs rhs)) p)
    (f : Extension w v) :
    ∃ k e, (t == dst) = true ∧ s.visible.Resolves (components id) k ∧ site? t k = some e ∧
      matchesSite t s id xs rhs k e = true ∧ p = publication k ∧
      ∃ c : w.frag.Const e.scheme, w.lookup k = some ⟨e.scheme, c⟩ ∧
        v.lookup k = some ⟨e.scheme, f.hom _ c⟩ ∧
        v.runtimeAt f.types_eq _ (f.hom _ c) = w.runtime _ c := by
  cases h with
  | @rep _ _ _ _ k e on address entry shape found =>
    change (w.lookup k).map Sigma.fst = some e.scheme at found
    cases lookup : w.lookup k with
    | none => simp [lookup] at found
    | some a =>
      rcases a with ⟨ty, c⟩
      simp only [lookup, Option.map_some, Option.some.injEq] at found
      subst ty
      exact ⟨k, e, on, address, entry, shape, rfl, c, lookup, f.lookup lookup,
        congrFun (congrFun f.runtime_reduct _) c⟩

end Silmaril.Logic.Lem.Library.Lists.Proofs
