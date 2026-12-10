module

public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.NameRestriction.Sections

/-! # Name sections in every admitted datatype declaration -/

public section
namespace Silmaril.Logic.Lem
open Datatype.Source

theorem Datatype.Source.DeclaresAll.unrestricted {k E ds F} (h : DeclaresAll k E ds F) :
    ∀ d ∈ ds, Unrestricted d :=
  NameRestriction.Proofs.declared_sections h

/-- Covers nested modules, continuations and the two special opaque import paths. -/
theorem Standard.Linked.unrestricted {t ss k ds} (a : Standard.Linked t ss)
    (src : Elaboration.InSources a.source.inputs k (.types ds)) :
    ∀ d ∈ ds, Unrestricted d :=
  NameRestriction.Proofs.sections a src

end Silmaril.Logic.Lem
