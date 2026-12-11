module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Structural.Description.HOL4.Defs
import Silmaril.Logic.Lem.Library.Structural.Description.HOL4.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Maybe

/-! # Use the description exported by an arbitrary Standard link in both targets -/

public section
namespace Silmaril.Logic.Lem.Standard
open Library.Structural Elaboration
open Description (meaning)

variable {t : Surface.Target} {ss : Sources} {d : Linked t ss} {path : Key}

variable {old : List Core.TypeCtor} {h : (Maybe.group old).Realizes d.prepared.types}
    {u : Shallow.Value d.development path descriptionScheme}
    (law : DescriptionEquation h u)

section
open HOL4.FromLem.Datatype.Maybe
open HOL4 (TypeOps)
variable {O : TypeOps} {B : HOL4.FromLem.Library O} {fresh : O head = none}
  (A : HOL4.Ty (pin B fresh).ops 0) (X : HOL4.Model (sig B fresh))
  (p : HOL4.Value X.families A → Bool)

include law in
/-- Compare at the full HOL4 argument carrier. The target constructors
interpret the decoded result, without assuming printer agreement. -/
theorem DescriptionEquation.hol4 :
    let δ : Core.TyEnv 1 := fun _ => ⟨HOL4.Value X.families A, @HOL.defaultValue _ X.families.toHOL A.lower⟩
    (descriptionT B fresh A).closed X p =
      (Maybe.unpack h (fun _ => δ 0) (u.apply δ p)).elim
        ((noneT B fresh A).closed X) ((someT B fresh A).closed X) := by
  dsimp only
  erw [law _, meaning, Maybe.unpack_pack]
  exact description_eq A X _ p
end

open Isabelle.HOL.Native
open HOLLight (Carrier Eval)
universe v

include law in
/-- An injection suffices when the operand agrees on its image and has no
additional witnesses. The checked term uses Isabelle/HOL optional choice. -/
theorem DescriptionEquation.isabelle {sig : HOLLight.Signature} {Γ : List HOLLight.Ty} {N : HOLLight.Model.{v} sig}
    {ρ : HOLLight.TypeValuation.{v}} {ν : HOLLight.FreeEnv N ρ} {η : HOLLight.BoundEnv N ρ Γ}
    {a : HOLLight.Ty} (ha : a.WellFormed sig.tyOps) (δ : Core.TyEnv 1)
    (i : (δ 0).carrier ↪ (HOLLight.Value N ρ a).val) (p : (δ 0).carrier → Bool)
    (q : HOLLight.Value N ρ (Optional.predTy a))
    (agree : ∀ x, p x = true ↔ Carrier.Truth (q (i x)))
    (support : ∀ y, Carrier.Truth (q y) → ∃ x, i x = y)
    {s : HOLLight.Tm} (hs : Eval N ρ ν η s (Optional.predTy a) q) :
    Eval N ρ ν η (.app (Optional.uniqueQuote.{v} (Γ := Γ) ha).term s) (Optional.predTy a)
      (ToIsabelle.Maybe.embed h (fun _ => δ 0) i (u.apply δ p)) := by
  erw [law δ]
  exact ToIsabelle.Maybe.unique_value h (fun _ => δ 0) i p q agree support ▸
    ((Optional.uniqueQuote ha).eval N ρ ν η).app hs
end Silmaril.Logic.Lem.Standard
