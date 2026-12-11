module

public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms

/-! # Target readings of the exported projections after a model-preserving import -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker
open Core

variable {I : TypeModel} {O : @Observations I} {F G : Fragment} {M : @Model I F} {N : @Model I G}
    {n : Nat} {a : Ty n} (inc : Includes N M) {p : Pat M a} {u : Closed F a}
    {δ : TyEnv n} {σ : Env δ (p.scope []).ctx}

/-- Both readings recover the same slot of any relational match.
`Hits` supplies such a match at every specialization. -/
theorem project_targets (hit : p.Matches δ (u.value M δ) [] (fun i => i.elim0) σ)
    (i : Fin (p.scope []).length) (V : HOL4.FromLem.Family.Vocabulary n) (stem : String) :
    let saved := (project p u i).map inc.hom
    HOL4.FromLem.Family.read V saved stem N δ = σ i ∧
      ToIsabelle.value (ToIsabelle.encodeTable N) saved δ = ToIsabelle.nativeEquiv I δ _ (σ i) := by
  have eq : ((project p u i).map inc.hom).value N δ = σ i :=
    (inc.eval δ _ _).trans (p.eval_feed (l := []) δ u (.var i) _ σ hit)
  simp only [HOL4.FromLem.Family.read_eq, ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, eq, and_self]

end Silmaril.Logic.Lem.Pattern.Linker
