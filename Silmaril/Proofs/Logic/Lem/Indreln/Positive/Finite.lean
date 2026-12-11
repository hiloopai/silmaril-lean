module

public import Silmaril.Logic.Lem.Indreln.Positive.Defs
public import Silmaril.Logic.Lem.Indreln.Binders.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Proofs

open Core Binders
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  (M : Model F) (δ : TyEnv n) (r : Rule F σ) (X : Relations T σ δ) (ρ : Env δ r.locals.types)

private theorem on : (ofRule r).enabled (Compile.model M) δ X ρ ↔ r.premise.holds M δ X ρ := by
  simp only [Clause.enabled, ofRule, Compile.eval_premise, pull_outer, pull_inner,
    relations_characteristic]

private theorem head : (ofRule r).result (Compile.model M) δ X ρ = r.head.fact M δ ρ := by
  simp only [Clause.result, ofRule, Atom.fact, Compile.expr, Term.eval_map, eval_rename, pull_inner]
  rfl

theorem consequences_ofRule (B : Block F σ) :
    consequences (Compile.model M) δ (B.rules.map ofRule) = Indreln.consequences M δ B.ruleSet := by
  funext X i
  ext xs
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    obtain ⟨ρ, hp, he⟩ := h
    exact ⟨r, hr, ρ, (on M δ r X ρ).mp hp, (head M δ r X ρ).symm.trans he⟩
  · rintro ⟨r, hr, ρ, hp, he⟩
    exact ⟨ofRule r, List.mem_map_of_mem hr, ρ, (on M δ r X ρ).mpr hp, (head M δ r X ρ).trans he⟩

end Silmaril.Logic.Lem.Indreln.Positive.Proofs
