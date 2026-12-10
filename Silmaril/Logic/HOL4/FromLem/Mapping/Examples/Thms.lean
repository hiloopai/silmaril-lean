module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Examples.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Mapping.Examples

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Mapping.Examples

open Lem
open Elaboration (Key World Namespace)
open FromLem.Examples (flipType)
open HOL4.Examples (flipScheme cDef)
variable {O : TypeOps} (B : Library O)

theorem parsed : parsedPlan = some fixed :=
  Proofs.Logic.HOL4.FromLem.Mapping.parsed

theorem planned :
    (plan "switch" [flip.target] [flip, reverseArgs] []).map Subtype.val = some fixed := by rfl

/-- Generated locals yield to the reserved rename. The import and rename are unchanged. -/
example : ((plan "switch" [flip.target] [flip, reverseArgs] [(["Switch", "helper"], "reverse_args")]).map
    fun p => p.val.val.map Route.target) =
      some [flip.target, reverseArgs.target, ⟨"switch", "reverse_args_"⟩] := by decide

example : (plan "switch" [flip.target, reverseArgs.target] [flip, reverseArgs] []).isNone := by decide
example : (plan "switch" [] [flip] []).isNone := by decide
example : (plan "switch" [flip.target] [flip, {flip with source := ["Other", "flip"]}] []).isNone := by decide
example : qualified "C" = none ∧ qualified "min$C" = none ∧ qualified "A$B$C" = none := by decide

theorem accepted :
    annotate (lookup fixed functions B cDef.target ids) wrapper = some (wrapped B) := rfl

theorem local_accepted :
    newLocal fixed functions B cDef.target flipType reverseArgs = some (renamed B) := rfl

theorem script :
    reverseDef B = hol4_def%["switch"$"reverse_args" : flipScheme := fun f => [cDef.ref Fam.var] f] :=
  rfl

/-- An actual reference to the same name at the wrong scheme fails. -/
def wrong : Definition (Signature.empty O) where
  key := flip.target
  external := by decide
  fresh := rfl
  scheme := ⟨0, .bool, fun i => i.elim0⟩
  rhs := .bool true

example : annotate (lookup fixed functions B wrong.target ids) wrapper = none := rfl
example : annotate (lookup fixed functions B (Signature.empty O) ids) wrapper = none := rfl
example : newLocal fixed functions B cDef.target flipType flip = none := rfl

variable {T : Core.TypeModel}

/-- Correct lookup and typing alone cannot justify an import. -/
theorem needs_equation (H : Families O) :
    ¬ Compatible (@functions.model T) (opaqueC H) (fun _ => .bool) (wrapped B) :=
  Proofs.Logic.HOL4.FromLem.Mapping.needs_equation B H

theorem used_import (X : Model (cDef (O := O)).target) (σ : Fin 3 → Ty O 0)
    (std : Standard B X.families)
    (eq : (cDef.equation σ).closed X = true) :
    Compatible (@functions.model T) X σ (wrapped B) := by
  refine ⟨(heq_of_eq ((cDef.equation_iff X σ).1 eq)).trans ?_, trivial⟩
  exact closed_agrees (L := FromLem.Examples.emptyLink B)
    (M := FromLem.Examples.emptyModel) (N := X.reduct cDef.inclusion) std
    (fun _ c => nomatch c) σ FromLem.Examples.flipBody

theorem reverse_value (X : Model (reverseDef B).target) (σ : Fin 3 → Ty O 0)
    (std : Standard B X.families) (h : ((reverseDef B).equation σ).closed X = true)
    (hc : (cDef.equation σ).closed (X.reduct (reverseDef B).inclusion) = true) :
    HEq (((reverseDef B).ref σ).closed X) (wrapper.value (@functions.model T) (params X.families σ)) :=
  Fresh.value _ (renamed B) (wrapped B) σ X std (used_import B _ σ std hc) h

/-- A witness for both equations, simultaneously at every instance. -/
theorem realized (sep : B.Separated) (T : Core.TypeModel) :
    ∃ X : Model (reverseDef B).target, @Standard _ T B X.families ∧
      ∀ σ, ((reverseDef B).equation σ).closed X = true ∧
        (cDef.equation σ).closed (X.reduct (reverseDef B).inclusion) = true := by
  obtain ⟨H, std⟩ := realize_types sep T
  refine ⟨(reverseDef B).expand (cDef.expand (Model.empty H)), std, fun σ => ⟨(reverseDef B).expand_models _ σ, ?_⟩⟩
  rw [Definition.reduct_expand]; exact cDef.expand_models _ _

namespace Linked

theorem checked : check B = some (expected B) :=
  Proofs.Logic.HOL4.FromLem.Mapping.check_linked B

/-- The actual dependent claim follows in the declared theory. -/
theorem entails :
    (room (truth (O := O)).target).Entails (Set.range truth.equation) (expected B) := by
  intro N h
  let σ := fun i : Fin 0 => ty B (Fin.elim0 i : Core.Ty 0)
  exact (truth.equation_iff N.as σ).1 (h _ ⟨σ, rfl⟩)

end Linked
end Silmaril.Logic.HOL4.FromLem.Mapping.Examples
