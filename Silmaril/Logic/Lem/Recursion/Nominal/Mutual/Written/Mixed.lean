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

theorem runtime_laws : v.Laws ns w.runtime :=
  ⟨w.dataLaw (by simp [v.active]), w.listsLaw (by simp [v.active]),
    Pattern.Source.realizes (ps := []) (R := v.resolver ns) v.lists, Read.Inline.runtime_equations⟩

theorem realizesAt {M : @Model w.types w.frag} (h : v.Laws ns M) (δ : TyEnv 0) :
    @Realizes [] _ w.types _ M δ (v.code ns) (v.ready ns) (v.meaningAt ns M δ) :=
  Proofs.realizesAt v ns h δ

theorem realizes (δ : TyEnv 0) :
    @Realizes [] (v.forms ns) w.types w.frag w.runtime δ (v.code ns) (v.ready ns) (v.meaning ns δ) :=
  v.realizesAt ns (v.runtime_laws ns) δ

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.ScopeData
