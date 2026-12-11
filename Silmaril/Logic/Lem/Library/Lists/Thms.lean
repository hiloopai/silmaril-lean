module

public import Silmaril.Logic.Lem.Library.Lists.Defs
public import Silmaril.Logic.Lem.Library.Lists.Equality.Thms
public import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
public import Silmaril.Logic.Lem.Library.Lists.Extra.Thms
public import Silmaril.Logic.Lem.Library.Lists.Fold.Thms
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Thms
public import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Extension

/-! # Canonical subjects and interpretation after linking further files -/

public section
namespace Silmaril.Logic.Lem.Library.Lists
open Elaboration

variable {w v : World} {t dst : Surface.Target} {s : Scope} {p : Publication}
    {id : Surface.Path} {xs : List Surface.Name} {rhs : Surface.TermRep}

/-- The lexical site still denotes the same polymorphic symbol. Any
domain-restricted equation proved for it transports by the last equality. -/
theorem Records.repAt (h : Records t w.frame s (.directive (.termRep dst .function id xs rhs)) p)
    (f : Extension w v) :
    ∃ k e, (t == dst) = true ∧ s.visible.Resolves (components id) k ∧ site? t k = some e ∧
      matchesSite t s id xs rhs k e = true ∧ p = publication k ∧
      ∃ c : w.frag.Const e.scheme, w.lookup k = some ⟨e.scheme, c⟩ ∧
        v.lookup k = some ⟨e.scheme, f.hom _ c⟩ ∧
        v.runtimeAt f.types_eq _ (f.hom _ c) = w.runtime _ c :=
  Proofs.repAt h f

end Silmaril.Logic.Lem.Library.Lists
