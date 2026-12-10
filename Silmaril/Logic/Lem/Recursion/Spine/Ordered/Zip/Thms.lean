module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Zip

/-! # The exported zip, its original equations and its target values -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip
open Core

/-- The only extra named symbol in the small declaration frame is
the imported constructor. Its law is needed to identify the result
with list zip, independently of termination. -/
theorem targets_iff {I : TypeModel} (M : Model world.frag) (hd : M.reduct world.data = Data.model)
    (hl : M.reduct world.lists = Lists.model) (hc : Constructor (F := world.frag) (.inr .fresh) M)
    (f : Model (decl type)) :
    code.original.Targets world.lists (M.sum f) ↔ f = expected :=
  Proofs.targets M hd hl hc f

theorem linked_ok (isa : Bool) : Lem.Standard.linkSources (target isa) _ = .ok (project isa) :=
  inputs.standard_ok _

/-- Both selections of the literal files return the truncating zip
at every pair of type arguments. -/
theorem linked (isa : Bool) (δ : TyEnv 2) : (value isa).apply δ = List.zip :=
  Proofs.linked isa δ

abbrev types (isa : Bool) := (project isa).prepared.types
abbrev finalWorld (isa : Bool) := (project isa).development.world
def runtime (isa : Bool) : @Model (types isa) (finalWorld isa).frag :=
  (finalWorld isa).runtimeAt (project isa).development.files.extension.types_eq

def term (isa : Bool) : Term (finalWorld isa).frag Fin.elim0 type :=
  Indreln.Binders.global (value isa).symbol

theorem term_value (isa : Bool) (δ : TyEnv 2) :
    @Term.value _ (types isa) _ _ (runtime isa) (term isa) δ = List.zip :=
  linked isa δ

open HOL4.FromLem

theorem hol4 {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (finalWorld false).frag S) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard _ (types false) B N.families)
    (globals : Agrees L (runtime false) N) (σ : Fin 2 → HOL4.Ty O 0) :
    HEq (((closed L (term false)).subst σ).closed N)
      (@List.zip ((params N.families σ) 0).carrier ((params N.families σ) 1).carrier) :=
  (closed_agrees std globals σ (term false)).trans (heq_of_eq (term_value false _))

/-- One interpretation suffices for every ground instance of the
linked symbol. The hypothesis is about names and type operators. -/
theorem hol4_model {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (finalWorld false).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧ Agrees L (runtime false) N ∧
      ∀ σ : Fin 2 → HOL4.Ty O 0, HEq (((closed L (term false)).subst σ).closed N)
        (@List.zip ((params N.families σ) 0).carrier ((params N.families σ) 1).carrier) := by
  obtain ⟨_, std⟩ := realize_types sep (types false)
  obtain ⟨N, rfl, agree⟩ := realize std inj (runtime false)
  exact ⟨N, std, agree, hol4 L N std agree⟩

theorem isabelle (δ : TyEnv 2) (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let h := ToIsabelle.fits (term true)
    let N := (ToIsabelle.frame (term true)).model (runtime true) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result List.zip := by
  let _ := types true
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (term_value true δ))

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip
