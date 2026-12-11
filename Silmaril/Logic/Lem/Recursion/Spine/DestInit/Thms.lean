module

public import Silmaril.Logic.Lem.Recursion.Spine.DestInit.Defs
public import Silmaril.Logic.Lem.Recursion.Targets.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.DestInit

/-! # Splitting off the last element in the pinned List development -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.DestInit
open Core

theorem linked_ok (isa : Bool) : Lem.Standard.linkSources (target isa) sources = .ok (project isa) :=
  inputs.standard_ok _

/-- Also covers calls to the inferred export with a nonempty reversed prefix. -/
theorem linked (isa : Bool) (δ : TyEnv 1) : (value isa).apply δ = @expected (δ 0).carrier :=
  Proofs.linked isa δ

theorem no_self (isa : Bool) : ∀ r ∈ ToHOL.refs (body isa), r.scheme ≠ ⟨1, ty⟩ :=
  Proofs.no_self isa

theorem body_value (isa : Bool) (δ : TyEnv 1) :
    @Term.value _ (types isa) _ _ (runtime isa) (body isa) δ = @expected (δ 0).carrier :=
  (Proofs.body_eq isa δ).trans (linked isa δ)

/-- The two source laws, with the actual imported constructors at the pair type. -/
theorem dest_init_nil (isa : Bool) (δ : TyEnv 1) :
    (dest isa).apply δ [] = (nothing isa).apply (params isa δ) :=
  Proofs.empty isa δ

theorem dest_init_snoc (isa : Bool) (δ : TyEnv 1) (x : (δ 0).carrier) (xs : List (δ 0).carrier) :
    (dest isa).apply δ (xs ++ [x]) = (just isa).apply (params isa δ) (xs, x) :=
  Proofs.snoc isa δ x xs

theorem public_value (isa : Bool) (δ : TyEnv 1) : (dest isa).apply δ = result isa δ :=
  Proofs.public_value isa δ

theorem wrapper_value (isa : Bool) (δ : TyEnv 1) :
    @Term.value _ (types isa) _ _ (runtime isa) (publicBody isa) δ = result isa δ :=
  (Proofs.wrapper_eq isa δ).trans (public_value isa δ)

theorem after (isa : Bool) {v : Elaboration.World} (e : Elaboration.Extension (world isa) v)
    (δ : TyEnv 1) :
    let M := v.runtimeAt (e.types_eq.trans (project isa).development.files.extension.types_eq)
    M _ (e.hom _ (dest isa).symbol) δ = result isa δ := by
  have h := e.runtimeAt_reduct (project isa).development.files.extension.types_eq
  exact (congrFun (congrFun (congrFun h _) (dest isa).symbol) δ).trans (public_value isa δ)

open HOL4.FromLem

/-- Agreement on the imports of the fold suffices, with no agreement on its own name. -/
theorem hol4_body {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (world false).frag S) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard _ (types false) B N.families)
    (σ : Fin 1 → HOL4.Ty O 0) (uses : OnUses (AgreesAt L (runtime false) N σ) (body false)) :
    HEq (((closed L (body false)).subst σ).closed N)
      (@expected ((HOL4.FromLem.params N.families σ) 0).carrier) :=
  (eval_uses std σ (body false) uses _ _ _ (fun i => i.elim0)).trans (heq_of_eq (body_value false _))

theorem hol4_generated (δ : TyEnv 1) :
    letI := types false
    Family.read (Family.supply 1) (publicBody false) "dest_init" (runtime false) δ = result false δ :=
  letI := types false
  (Family.read_eq ..).trans (wrapper_value false δ)

theorem isabelle (δ : TyEnv 1) (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let h := ToIsabelle.fits (publicBody true)
    let N := (ToIsabelle.frame (publicBody true)).model (runtime true) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result (result true δ) := by
  let _ := types true
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (wrapper_value true δ))

end Silmaril.Logic.Lem.Recursion.Spine.DestInit
