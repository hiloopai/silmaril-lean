module

public import Silmaril.Logic.Lem.Recursion.Spine.Partition.Defs
public import Silmaril.Logic.Lem.Recursion.Targets.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Partition

/-! # Stable partition at every instance of the two linked developments -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Partition
open Core

theorem linked_ok (isa : Bool) : Lem.Standard.linkSources (target isa) sources = .ok (project isa) :=
  inputs.standard_ok _

/-- All inputs on the allocated datatype, with no constraint on either payload. -/
theorem linked (isa : Bool) (δ : TyEnv 2) :
    (value isa).apply δ = expected (checked isa) δ :=
  Proofs.linked isa δ

/-- The constructors in the same file implement the two injections of the sum view. -/
theorem inject_eq (isa : Bool) (δ : TyEnv 2) : inject isa δ = rep (checked isa) δ :=
  Proofs.inject_eq isa δ

/-- Send each payload through its linked constructor. Order and repetitions are preserved. -/
theorem linked_sum (isa : Bool) (δ : TyEnv 2) (xs : List (Item δ)) :
    (value isa).apply δ (xs.map (inject isa δ)) = split δ xs :=
  Proofs.linked_sum isa δ xs

/-- Characterize agreement with a foreign operation by the three equations alone. -/
theorem agrees_iff (isa : Bool) (δ : TyEnv 2) (g : List (Item δ) → Output δ) :
    (∀ xs, (value isa).apply δ (xs.map (inject isa δ)) = g xs) ↔ Clauses δ g := by
  simp only [linked_sum, Proofs.clauses]
  exact ⟨fun h => (funext h).symm, fun h xs => congrFun h.symm xs⟩

@[expose] def booleans : TyEnv 2 := fun _ => ⟨Bool, false⟩

/-- The input and result of the upstream assertion, using the resolved constructors. -/
theorem partitionEither_1 (isa : Bool) :
    (value isa).apply booleans
      ([.inl true, .inr false, .inr false, .inl false, .inr true].map (inject isa booleans)) =
        ([true, false], [false, false, true]) := by
  erw [linked_sum]
  rfl

/-- Subsequent checked files preserve the value at the transported symbol. -/
theorem after (isa : Bool) {v : Elaboration.World} (e : Elaboration.Extension (finalWorld isa) v)
    (δ : TyEnv 2) :
    let M := v.runtimeAt (e.types_eq.trans (project isa).development.files.extension.types_eq)
    M _ (e.hom _ (value isa).symbol) δ = expected (checked isa) δ := by
  have h := e.runtimeAt_reduct (project isa).development.files.extension.types_eq
  exact (congrFun (congrFun (congrFun h _) (value isa).symbol) δ).trans (linked isa δ)

theorem term_value (isa : Bool) (δ : TyEnv 2) :
    @Term.value _ (types isa) _ _ (runtime isa) (term isa) δ = expected (checked isa) δ := by
  let _ := types isa
  let r : Ref (finalWorld isa).frag 2 := ⟨_, (value isa).symbol, Ty.param⟩
  exact (eq_of_heq (r.eval_term ty.subst_id (runtime isa) δ (emptyEnv δ))).trans (linked isa δ)

/-- Only other schemes occur in the saved body. -/
theorem no_self (isa : Bool) : ∀ r ∈ ToHOL.refs (body isa), r.scheme ≠ ⟨2, ty⟩ :=
  Proofs.no_self isa

theorem body_value (isa : Bool) (δ : TyEnv 2) :
    @Term.value _ (types isa) _ _ (runtime isa) (body isa) δ = expected (checked isa) δ :=
  Proofs.body_value isa δ

open HOL4.FromLem

/-- Agreement is required only on the instances used in the closed fold. -/
theorem hol4_body {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (finalWorld false).frag S) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard _ (types false) B N.families)
    (σ : Fin 2 → HOL4.Ty O 0) (uses : OnUses (AgreesAt L (runtime false) N σ) (body false)) :
    HEq (((closed L (body false)).subst σ).closed N)
      (expected (checked false) (params N.families σ)) :=
  (eval_uses std σ (body false) uses _ _ _ (fun i => i.elim0)).trans (heq_of_eq (body_value false _))

/-- A fresh ground definition from the fold, with automatic names and no link hypothesis. -/
theorem hol4_generated (δ : TyEnv 2) :
    letI := types false
    Family.read (Family.supply 2) (body false) "SUM_PARTITION" (runtime false) δ = expected (checked false) δ :=
  letI := types false
  (Family.read_eq ..).trans (body_value false δ)

theorem hol4 {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (finalWorld false).frag S) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard _ (types false) B N.families)
    (globals : Agrees L (runtime false) N) (σ : Fin 2 → HOL4.Ty O 0) :
    HEq (((closed L (term false)).subst σ).closed N)
      (expected (checked false) (params N.families σ)) :=
  (closed_agrees std globals σ (term false)).trans (heq_of_eq (term_value false _))

theorem hol4_model {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (finalWorld false).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧ Agrees L (runtime false) N ∧
      ∀ σ : Fin 2 → HOL4.Ty O 0, HEq (((closed L (term false)).subst σ).closed N)
        (expected (checked false) (params N.families σ)) := by
  obtain ⟨_, std⟩ := realize_types sep (types false)
  obtain ⟨N, rfl, agree⟩ := realize std inj (runtime false)
  exact ⟨N, std, agree, hol4 L N std agree⟩

/-- Denotation of the checked closed fold in its generated frame. -/
theorem isabelle (δ : TyEnv 2) (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let h := ToIsabelle.fits (body true)
    let N := (ToIsabelle.frame (body true)).model (runtime true) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result (expected (checked true) δ) := by
  let _ := types true
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (body_value true δ))

end Silmaril.Logic.Lem.Recursion.Spine.Partition
