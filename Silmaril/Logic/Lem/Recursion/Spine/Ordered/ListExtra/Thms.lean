module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
public import Silmaril.Logic.Lem.Library.Lists.Extra.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.ListExtra

/-! # Original recursive equations, imported failure choices and linked target values -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra
open Core Library.Lists

variable (d : Op)

section
local instance : TypeModel := world.types

/-- The checked original rows hold, including the messages and reconstructed tails. -/
theorem equations (err : Failure) :
    (code d).Equations ((interpretation err).sum (expected d err)) :=
  Proofs.source_value d err

/-- The target equations uniquely determine the function for each
choice of the imported failure operation. -/
theorem targets_iff (err : Failure) (f : Model (decl d.ty)) :
    (code d).original.Targets world.lists ((interpretation err).sum f) ↔ f = expected d err :=
  Proofs.targets d err f

/-- On a mismatch the earlier recursive steps still contribute pairs. -/
theorem zip_failure (err : Failure) (δ : TyEnv 2) (xs : List (δ 0).carrier) (ys : List (δ 1).carrier) :
    (expected .zip err) _ .fresh δ xs ys =
      (xs.zip ys).append (if xs.length = ys.length then [] else
        Op.zip.bad err (listCarrier (prodCarrier (δ 0) (δ 1)))) :=
  Extra.zip_exact _ xs ys

end

theorem linked_ok (isa : Bool) : Lem.Standard.linkSources (target isa) sources = .ok (project isa) :=
  inputs.standard_ok _

/-- The designated interpretation at every instance of the declared scheme. -/
theorem linked (isa : Bool) (δ : TyEnv d.params.length) :
    (value d isa).apply δ = @Op.fn (types isa) standardFailure d δ :=
  Proofs.linked d isa δ

theorem last (isa : Bool) (δ : TyEnv 1) (xs : List (δ 0).carrier) (h : xs ≠ []) :
    (value .last isa).apply δ xs = xs.getLast h := by
  rw [linked]
  exact Extra.last_eq _ xs h

theorem last_empty (isa : Bool) (δ : TyEnv 1) : (value .last isa).apply δ [] = (δ 0).point := by
  rw [linked]
  exact Extra.last.eq_1 _

theorem init (isa : Bool) (δ : TyEnv 1) (xs : List (δ 0).carrier) :
    (value .init isa).apply δ xs = xs.dropLast := by
  rw [linked]
  exact Extra.init_nil_failure xs

theorem zipSameLength (isa : Bool) (δ : TyEnv 2) (xs : List (δ 0).carrier) (ys : List (δ 1).carrier) :
    (value .zip isa).apply δ xs ys = xs.zip ys := by
  rw [linked]
  exact Extra.zip_nil_failure xs ys

theorem term_value (isa : Bool) (δ : TyEnv d.params.length) :
    @Term.value _ (types isa) _ _ (runtime isa) (term d isa) δ = @Op.fn (types isa) standardFailure d δ := by
  cases d <;> exact linked _ isa δ

open HOL4.FromLem

theorem hol4 {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (finalWorld false).frag S) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard _ (types false) B N.families)
    (globals : Agrees L (runtime false) N) (σ : Fin d.params.length → HOL4.Ty O 0) :
    HEq (((closed L (term d false)).subst σ).closed N)
      (@Op.fn (types false) standardFailure d (params N.families σ)) :=
  (closed_agrees std globals σ (term d false)).trans (heq_of_eq (term_value d false _))

/-- One standard realization serves all three functions and all ground instances. -/
theorem hol4_model {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (finalWorld false).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧ Agrees L (runtime false) N ∧
      ∀ (op : Op) (σ : Fin op.params.length → HOL4.Ty O 0), HEq (((closed L (term op false)).subst σ).closed N)
        (@Op.fn (types false) standardFailure op (params N.families σ)) := by
  obtain ⟨_, std⟩ := realize_types sep (types false)
  obtain ⟨N, rfl, agree⟩ := realize std inj (runtime false)
  exact ⟨N, std, agree, fun op => hol4 op L N std agree⟩

theorem isabelle (δ : TyEnv d.params.length) (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let h := ToIsabelle.fits (term d true)
    let N := (ToIsabelle.frame (term d true)).model (runtime true) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result (d.fn standardFailure δ) := by
  let _ := types true
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (term_value d true δ))

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra
