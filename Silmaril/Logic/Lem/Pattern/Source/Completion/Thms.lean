module

public import Silmaril.Logic.Lem.Pattern.Source.Completion.Defs
public import Silmaril.Logic.Lem.Pattern.Source.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Completion

/-! # Completed pattern trees retain the same ordered interpretation -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Completion
open Core Linker Elaboration Reconstruction.Expression

variable {w : World} {P : Profile} {r : Rules} {ps : List String} {ns : Namespace}
  (hr : w.rules = some r) (lib : Imports w.frame) (v : P.Evidence w.frame)
  (L : @Includes w.types _ _ w.runtime (@Lists.model w.types))

include hr in
/-- Permission for the particular syntax and typed lowerings of *all*
children justify the original rule in the containing world. -/
theorem licensed :
    Licensed w ns (code (R := P.resolver v lib ns ps) L) (ready P r) :=
  Proofs.completion_licensed hr lib v L

/-- The existing source interpretation selects the first matching arm
in its lexical environment and returns the result carrier's point on a miss. -/
theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code (R := P.resolver v lib ns ps) L) (ready P r) (meaning δ) :=
  fun tag bs _ => evaluation L δ tag bs

theorem realizesAt {D : TypeModel} (hd : w.types = D) (δ : TyEnv ps.length) :
    Realizes (w.runtimeAt hd) δ (code (R := P.resolver v lib ns ps) L) (ready P r)
      (meaningAt (P.resolver v lib ns ps) hd δ) := by
  cases hd
  exact realizes lib v L δ

end Silmaril.Logic.Lem.Pattern.Source.Completion
