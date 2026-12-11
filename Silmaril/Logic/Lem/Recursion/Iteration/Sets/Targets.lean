module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition

/-! # Interpretations of the checked exports, independent of native printer metadata -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets
open Core
noncomputable section
attribute [local irreducible] project value
variable (isa : Bool) (k : Kind) (δ : TyEnv 1)

abbrev world := (project isa).development.world

def runtime : @Model (types isa) (world isa).frag :=
  (world isa).runtimeAt (project isa).development.files.extension.types_eq

def term : Term (world isa).frag Fin.elim0 (.arr .bool (k.type state)) :=
  Indreln.Binders.global (value isa k).symbol

theorem term_value :
    @Term.value _ (types isa) _ _ (runtime isa) (term isa k) δ = expected isa δ k := by
  let _ := types isa
  let r : Ref (world isa).frag 1 := ⟨_, (value isa k).symbol, Ty.param⟩
  exact (eq_of_heq (r.eval_term (Ty.arr .bool (k.type state)).subst_id _ δ (emptyEnv δ))).trans (value_eq isa δ k)

private theorem follow {t reg w fs path s key} {b : Elaboration.Build t reg w fs}
    (r : Shallow.Value b path s) (name : r.key = key) (η : TyEnv s.arity)
    (u : @Val _ w.types η s.body) (eq : r.apply η = u) {v : Elaboration.World}
    (e : Elaboration.Extension b.world v) :
    v.lookup key = some ⟨s, e.hom s r.symbol⟩ ∧
      v.runtimeAt (e.types_eq.trans b.files.extension.types_eq) s (e.hom s r.symbol) η = u := by
  have h := e.runtimeAt_reduct b.files.extension.types_eq
  exact ⟨name ▸ e.lookup r.found, (congrFun (congrFun (congrFun h s) r.symbol) η).trans eq⟩

theorem after {v : Elaboration.World} (e : Elaboration.Extension (world isa) v) :
    v.lookup (key k) = some ⟨scheme k, e.hom (scheme k) (value isa k).symbol⟩ ∧
      (v.runtimeAt (e.types_eq.trans (project isa).development.files.extension.types_eq))
        (scheme k) (e.hom (scheme k) (value isa k).symbol) δ = expected isa δ k :=
  follow (value isa k) (identity isa k).1 δ _ (value_eq isa δ k) e

open HOL4.FromLem

theorem hol4_generated :
    letI := types false
    Family.read (Family.supply 1) (term false k) (String.intercalate "." (key k)) (runtime false) δ =
      expected false δ k :=
  letI := types false
  (Family.read_eq ..).trans (term_value false k δ)

/-- One realization covers both names at every ground type. -/
theorem hol4_model {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (world false).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧
      Agrees L (runtime false) N ∧ ∀ (k : Kind) (σ : Fin 1 → HOL4.Ty O 0),
        HEq (((closed L (term false k)).subst σ).closed N) (expected false (params N.families σ) k) := by
  obtain ⟨_, std⟩ := realize_types sep (types false)
  obtain ⟨N, rfl, agree⟩ := realize std inj (runtime false)
  exact ⟨N, std, agree, fun k σ => (closed_agrees std agree σ _).trans (heq_of_eq (term_value false k _))⟩

theorem isabelle (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let h := ToIsabelle.fits (term true k)
    let N := (ToIsabelle.frame (term true k)).model (runtime true) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result (expected true δ k) := by
  let _ := types true
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (term_value true k δ))

end
end Silmaril.Logic.Lem.Recursion.Iteration.Sets
