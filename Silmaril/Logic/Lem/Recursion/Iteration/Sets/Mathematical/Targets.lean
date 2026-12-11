module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Mathematical.Thms
public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Targets

/-! # Both named iteration symbols in extensions and their induced target models -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets
open Core
noncomputable section
attribute [local irreducible] project value
variable {isa : Bool} {v : Elaboration.World}

abbrev continued (e : Elaboration.Extension (world isa) v) : @Model (types isa) v.frag :=
  v.runtimeAt (e.types_eq.trans (project isa).development.files.extension.types_eq)

theorem mapped_value (e : Elaboration.Extension (world isa) v) (k : Kind) (δ : TyEnv 1) :
    letI := types isa
    ((term isa k).map e.hom).value (continued e) δ = mathematical isa δ k := by
  let _ := types isa
  erw [Term.value, Term.eval_map, show (continued e).reduct e.hom = runtime isa from e.runtimeAt_reduct _]
  exact (term_value isa k δ).trans (expected_eq isa δ k)

open HOL4.FromLem in
/-- One model realizes every ground instance of both extended symbols. -/
theorem hol4_after (e : Elaboration.Extension (world false) v)
    {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B v.frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧
      Agrees L (continued e) N ∧ ∀ (k : Kind) (σ : Fin 1 → HOL4.Ty O 0),
        HEq (((closed L ((term false k).map e.hom)).subst σ).closed N)
          (mathematical false (params N.families σ) k) := by
  obtain ⟨_, std⟩ := realize_types sep (types false)
  obtain ⟨N, rfl, agree⟩ := realize std inj (continued e)
  exact ⟨N, std, agree, fun k σ => (closed_agrees std agree σ _).trans (heq_of_eq (mapped_value e k _))⟩

/-- The translated Core term is independent of the Isabelle backend replacement. -/
theorem isabelle_after (e : Elaboration.Extension (world true) v)
    (k : Kind) (δ : TyEnv 1) (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let t := (term true k).map e.hom
    let h := ToIsabelle.fits t
    let N := (ToIsabelle.frame t).model (continued e) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result (mathematical true δ k) := by
  let _ := types true
  intro t h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (mapped_value e k δ))

end
end Silmaril.Logic.Lem.Recursion.Iteration.Sets
