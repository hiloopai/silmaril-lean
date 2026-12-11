module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Read.Combined.Binding

/-! # Recovering a written binding body under the combined Lem rules -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
open Elaboration
variable {t : Surface.Target} (p : Standard.Prepared t)

/-- The only extended lambda is a pattern function with the lexical
body as its sole child. Annotations use the ordinary typing rule. -/
theorem Under.binding_exposes {r : Rules} (inc : Component p.rules r p.types)
    (s : Mixed.WorldAt r p.types) (ps : List String) (ns : Namespace) :
    Binding.Exposes (Under.forms p inc s ps ns) :=
  Proofs.exposes p inc s ps ns

theorem At.binding_exposes (s : Mixed.WorldAt p.rules p.types) (ps : List String) (ns : Namespace) :
    Binding.Exposes (At.forms p s ps ns) :=
  Under.binding_exposes p (.refl _) s ps ns

theorem Guarded.binding_exposes (w : World) (ns : Namespace) (ps : List String) :
    Binding.Exposes (Guarded.Form p w ns ps) :=
  fun h => Under.binding_exposes p h.part ⟨w, h.rules_eq, h.types_eq⟩ ps ns h.tag

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
