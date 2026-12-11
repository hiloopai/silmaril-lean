module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Scope
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Written.Mixed

/-! # The joint source clauses at a nominal definition site -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.ScopeData
open Core Elaboration Reconstruction.Expression
variable {w : World} (v : ScopeData w) (ns : Namespace)

theorem licensed : Licensed w ns (v.code ns) (v.ready ns) :=
  Proofs.licensed v ns

theorem realizes (δ : TyEnv 0) :
    @Realizes [] (v.forms ns) w.types w.frag w.runtime δ (v.code ns) (v.ready ns) (v.meaning ns δ) :=
  Proofs.realizes v ns δ

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.ScopeData
