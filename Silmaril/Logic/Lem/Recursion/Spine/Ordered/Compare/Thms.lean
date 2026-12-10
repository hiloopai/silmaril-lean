module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Defs
public import Silmaril.Logic.Lem.Library.Lists.Equality.Thms
public import Silmaril.Logic.Lem.Recursion.Targets.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Compare

/-! # List equality at the actual Standard export and its closed translations -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare
open Core
open Classes.Examples (listEqualBy)

theorem linked_ok (isa : Bool) : Lem.Standard.linkSources (target isa) sources = .ok (project isa) :=
  inputs.standard_ok _

/-- No law on the supplied comparison is needed for the source algorithm. -/
theorem linked (isa : Bool) (δ : TyEnv 1) : (value isa).apply δ = @listEqualBy (δ 0).carrier :=
  Proofs.linked isa δ

/-- Mathematical equality of lists is justified exactly when the
chosen method recognizes equality of elements. Singletons detect any discrepancy. -/
theorem structural_iff (isa : Bool) (δ : TyEnv 1) (eq : (δ 0).carrier → (δ 0).carrier → Bool) :
    (∀ xs ys : List (δ 0).carrier, (value isa).apply δ eq xs ys = true ↔ xs = ys) ↔ Library.Lists.Equality.Structural eq := by
  rw [linked]
  change (∀ xs ys, listEqualBy eq xs ys = true ↔ xs = ys) ↔ _
  exact ⟨fun h x y => by simpa [listEqualBy] using h [x] [y], Library.Lists.Equality.listEqual⟩

theorem after (isa : Bool) {v : Elaboration.World} (e : Elaboration.Extension (finalWorld isa) v)
    (δ : TyEnv 1) :
    let M := v.runtimeAt (e.types_eq.trans (project isa).development.files.extension.types_eq)
    M _ (e.hom _ (value isa).symbol) δ = @listEqualBy (δ 0).carrier := by
  have h := e.runtimeAt_reduct (project isa).development.files.extension.types_eq
  exact (congrFun (congrFun (congrFun h _) (value isa).symbol) δ).trans (linked isa δ)

theorem no_self (isa : Bool) : ∀ r ∈ ToHOL.refs (body isa), r.scheme ≠ ⟨1, ty⟩ :=
  Proofs.no_self isa

theorem body_value (isa : Bool) (δ : TyEnv 1) :
    @Term.value _ (types isa) _ _ (runtime isa) (body isa) δ = @listEqualBy (δ 0).carrier :=
  (Proofs.body_eq isa δ).trans (linked isa δ)

open HOL4.FromLem

theorem hol4_body {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (finalWorld false).frag S) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard _ (types false) B N.families)
    (σ : Fin 1 → HOL4.Ty O 0) (uses : OnUses (AgreesAt L (runtime false) N σ) (body false)) :
    HEq (((closed L (body false)).subst σ).closed N)
      (@listEqualBy ((params N.families σ) 0).carrier) :=
  (eval_uses std σ (body false) uses _ _ _ (fun i => i.elim0)).trans (heq_of_eq (body_value false _))

theorem hol4_generated (δ : TyEnv 1) :
    letI := types false
    Family.read (Family.supply 1) (body false) "listEqualBy" (runtime false) δ = @listEqualBy (δ 0).carrier :=
  letI := types false
  (Family.read_eq ..).trans (body_value false δ)

theorem isabelle (δ : TyEnv 1) (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let h := ToIsabelle.fits (body true)
    let N := (ToIsabelle.frame (body true)).model (runtime true) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result (@listEqualBy (δ 0).carrier) := by
  let _ := types true
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (body_value true δ))

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare
