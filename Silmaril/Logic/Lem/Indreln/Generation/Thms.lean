module

public import Silmaril.Logic.Lem.Indreln.Generation.Defs
public import Silmaril.Logic.Lem.Indreln.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Check

/-! # Checking and reconstructing finite witnesses -/

public section

namespace Silmaril.Logic.Lem.Indreln.Generation

open Core

variable {T : TypeModel} {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  (M : Model F) (δ : TyEnv n)

theorem rule_iff (r : Rule F σ) (ρ : Env δ r.locals.types) (X : Relations T σ δ) :
    guards M δ ρ r.premise = true ∧ (∀ j, ((child r j).fact M δ ρ).holds X) ↔
      conjunctive r.premise = true ∧ r.premise.holds M δ X ρ :=
  Proofs.rule_iff M δ r ρ X

variable {δ} {B : Block F σ} (eqs : EqualArgs T σ δ)

theorem node_iff (k : Slot B) (ρ : Env δ (clause B k).locals.types)
    (sub : ∀ j, Witness T δ B (child (clause B k) j).rel)
    (xs : Args T σ δ (clause B k).head.rel) :
    check M eqs (.node k ρ sub) = some xs ↔
      guards M δ ρ (clause B k).premise = true ∧
      (∀ j, check M eqs (sub j) = some ((child (clause B k) j).fact M δ ρ).2) ∧
      ((clause B k).head.fact M δ ρ).2 = xs :=
  Proofs.node_iff M eqs k ρ sub xs

theorem check_valid {i : Fin m} (v : Witness T δ B i) (xs : Args T σ δ i) :
    check M eqs v = some xs ↔ Valid M v xs :=
  Proofs.check_valid M eqs v xs

theorem sound {i : Fin m} (w : Witness T δ B i) {xs : Args T σ δ i}
    (h : check M eqs w = some xs) : xs ∈ B.denotes M δ i :=
  Proofs.sound M eqs w h

theorem complete (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {i : Fin m} {xs : Args T σ δ i} (h : xs ∈ B.denotes M δ i) :
    ∃ w : Witness T δ B i, check M eqs w = some xs :=
  Proofs.complete M eqs hc h

theorem exists_iff (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {i : Fin m} (xs : Args T σ δ i) :
    (∃ w : Witness T δ B i, check M eqs w = some xs) ↔ xs ∈ B.denotes M δ i :=
  ⟨fun ⟨w, hw⟩ => sound M eqs w hw, complete M eqs hc⟩

/-- No decision procedure is needed to characterize the least family. -/
theorem valid_iff (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {i : Fin m} (xs : Args T σ δ i) :
    (∃ v : Witness T δ B i, Valid M v xs) ↔ xs ∈ B.denotes M δ i := by
  let eqs : EqualArgs T σ δ := fun _ => Classical.typeDecidableEq _
  simp only [← check_valid M eqs, exists_iff M eqs hc]

end Silmaril.Logic.Lem.Indreln.Generation
