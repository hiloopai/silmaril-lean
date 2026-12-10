module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Operations.Defs
import Silmaril.Proofs.Logic.Lem.Library.Structural.Maybe.Operations.Source

/-! # Option semantics of the linked higher-order operations -/

public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source
open Core Structural.Source

variable {D : TypeModel} (h : (group old).Realizes D)
  (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) (δ : TyEnv 2)

/-- The two parameter carriers may themselves be function spaces. -/
theorem map_rep (f : (δ 0).carrier → (δ 1).carrier) (x : Option (δ 0).carrier) :
    (mapRef h t ht).apply δ f (rep h (k := 1) δ x) = resultRep h δ (x.map f) := by
  rw [Operations.Proofs.parsed_map]
  exact Operations.Proofs.map_eval h _ (Operations.Proofs.laws h false) δ f x

/-- Every nominal continuation has this form since `resultRep` is onto. -/
theorem bind_rep (f : (δ 0).carrier → Option (δ 1).carrier) (x : Option (δ 0).carrier) :
    (bindRef h t ht).apply δ (rep h (k := 1) δ x) (fun y => resultRep h δ (f y)) =
      resultRep h δ (x.bind f) := by
  rw [Operations.Proofs.parsed_bind]
  exact Operations.Proofs.bind_eval h _ (Operations.Proofs.laws h true) δ f x

/-- Agreement of the named functions, including arbitrary nominal continuations. -/
theorem targets_agree :
    (mapRef h .hol (.inl rfl)).apply δ = (mapRef h .isabelle (.inr rfl)).apply δ ∧
    (bindRef h .hol (.inl rfl)).apply δ = (bindRef h .isabelle (.inr rfl)).apply δ :=
  ⟨(Operations.Proofs.parsed_map h .hol _ δ).trans (Operations.Proofs.parsed_map h .isabelle _ δ).symm,
   (Operations.Proofs.parsed_bind h .hol _ δ).trans (Operations.Proofs.parsed_bind h .isabelle _ δ).symm⟩

end Silmaril.Logic.Lem.Library.Structural.Maybe.Source
