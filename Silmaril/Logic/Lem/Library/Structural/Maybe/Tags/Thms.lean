module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Tags.Linked
import Silmaril.Proofs.Logic.Lem.Library.Structural.Maybe.Tags.Agreement

/-! # Agreement of both linked matches with their Isabelle comparison forms -/

public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Tags
open Core Structural.Source
variable {D : TypeModel} (h : (group old).Realizes D) (δ : TyEnv 1)

theorem equal_iff (x y : Input D (k := 0) δ) : equal h δ x y = true ↔ x = y :=
  Proofs.equal_iff h δ x y

theorem nothing_eq : nothing h δ = rep h (k := 0) δ none :=
  Proofs.nothing_eq h δ

/-- The Isabelle link retains the HOL-selected functions of the source slice. -/
theorem original (r : Comparison) :
    (ref h r).apply δ = if r.present then (justRef h).apply δ else (nothingRef h).apply δ :=
  Proofs.original h δ r

/-- All operands come from the same logical world. No equality dictionary is needed. -/
theorem agrees (r : Comparison) : (ref h r).apply δ = printed h δ r :=
  Proofs.agrees h δ r

end Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Tags
