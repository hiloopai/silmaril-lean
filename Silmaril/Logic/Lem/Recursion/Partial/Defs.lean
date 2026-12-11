module

public import Silmaril.Logic.Lem.Recursion.Defs
public import Silmaril.Semantics.Domain.Parameterized.Indexed.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Continuity

/-! # Least partial semantics and domain certificates -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Group

open Core Semantics.Domain OmegaCompletePartialOrder

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
  (g : Group F S) (M : Model F) (δ : TyEnv n)

/-- Continuity follows from the syntax, including result-dependent continuations. -/
theorem step_continuous : ωScottContinuous (g.step M : Table S δ Part → Table S δ Part) :=
  ωScottContinuous.of_apply₂ fun x =>
    Proofs.continuous M (g.frame x).body (g.frame x).env

noncomputable def bodyMap : Table S δ Part →𝒄 Table S δ Part :=
  ContinuousHom.ofFun (g.step M) (g.step_continuous M δ)

noncomputable def denote : Table S δ Part := fix (g.bodyMap M δ)

/-- Every member terminates at every input of this type instance. -/
def Total : Prop := ∀ x, (g.denote M δ x).Dom

/-- A total table need only preserve the results on the domain. -/
def Completes (f : Table S δ Id) : Prop :=
  ∀ x v, v ∈ g.denote M δ x → f x = v

/-- Arbitrary values outside the domain. This carries no unconditional equation. -/
noncomputable def complete (fallback : Table S δ Id) : Table S δ Id := by
  classical
  exact fun x => (g.denote M δ x).getOrElse (fallback x)

/-- Extract the defined results without a fallback. -/
noncomputable def solution (h : g.Total M δ) : Table S δ Id :=
  fun x => (g.denote M δ x).get (h x)

end Silmaril.Logic.Lem.Recursion.Group
