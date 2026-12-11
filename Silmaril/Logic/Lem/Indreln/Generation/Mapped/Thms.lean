module

public import Silmaril.Logic.Lem.Indreln.Generation.Mapped.Defs

import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Mapped

/-! # Exact range and erasure of certificates for mapped premises -/

public section
namespace Silmaril.Logic.Lem.Indreln.Generation.Mapped

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ}
  (M : Model F) (D : Demands T δ B) (eqs : EqualArgs T σ δ)

theorem least : IsLeast {X | Closed M D X} (denotes M D) :=
  Proofs.least M D

theorem empty : denotes M (B := B) (δ := δ) (fun _ _ => []) = B.denotes M δ :=
  Proofs.empty M

theorem verify_node (k : Slot B) (ρ : Env δ (clause B k).locals.types)
    (sub : ∀ j, Certificate D (child (clause B k) j).rel)
    (more : ∀ j : Fin (D k ρ).length, Certificate D ((D k ρ).get j).1)
    (xs : Args T σ δ (clause B k).head.rel) :
    verify M D eqs (.node k ρ sub more) = some xs ↔
      guards M δ ρ (clause B k).premise = true ∧
      (∀ j, verify M D eqs (sub j) = some ((child (clause B k) j).fact M δ ρ).2) ∧
      (∀ j, verify M D eqs (more j) = some ((D k ρ).get j).2) ∧
      ((clause B k).head.fact M δ ρ).2 = xs :=
  Proofs.verify_node M D eqs k ρ sub more xs

theorem sound {i} (v : Certificate D i) {xs : Args T σ δ i}
    (ok : verify M D eqs v = some xs) : xs ∈ denotes M D i :=
  Proofs.sound M D eqs v ok

theorem complete (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {i} {xs : Args T σ δ i} (hx : xs ∈ denotes M D i) :
    ∃ v, verify M D eqs v = some xs :=
  Proofs.complete M D eqs hc hx

variable (test : Fact T σ δ → Bool)

theorem check_node (k : Slot B) (ρ : Env δ (clause B k).locals.types)
    (sub : ∀ j, Witness T δ B (child (clause B k) j).rel)
    (xs : Args T σ δ (clause B k).head.rel) :
    check M D eqs test (.node k ρ sub) = some xs ↔
      guards M δ ρ (clause B k).premise = true ∧
      (∀ j, check M D eqs test (sub j) = some ((child (clause B k) j).fact M δ ρ).2) ∧
      (∀ f ∈ D k ρ, test f = true) ∧
      ((clause B k).head.fact M δ ρ).2 = xs :=
  Proofs.check_node M D eqs test k ρ sub xs

theorem reconstruct (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    (ht : ∀ k ρ f, f ∈ D k ρ → test f = true → f.holds (denotes M D))
    {i} (w : Witness T δ B i) {xs : Args T σ δ i}
    (ok : check M D eqs test w = some xs) :
    ∃ v, forget D v = w ∧ verify M D eqs v = some xs :=
  Proofs.reconstruct M D eqs test hc ht w ok

theorem project (ht : ∀ k ρ f, f ∈ D k ρ → f.holds (denotes M D) → test f = true)
    {i} (v : Certificate D i) {xs : Args T σ δ i} (ok : verify M D eqs v = some xs) :
    check M D eqs test (forget D v) = some xs :=
  Proofs.project M D eqs test ht v ok

/-- The full checker is exact without deciding the least predicate. -/
theorem verify_iff (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {i} (xs : Args T σ δ i) :
    (∃ v, verify M D eqs v = some xs) ↔ xs ∈ denotes M D i :=
  ⟨fun ⟨v, ok⟩ => sound M D eqs v ok, complete M D eqs hc⟩

/-- On the original layout, exactness requires tests only for facts
which can actually occur in mapped premises. -/
theorem check_iff (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    (ht : ∀ k ρ f, f ∈ D k ρ → (test f = true ↔ f.holds (denotes M D)))
    {i} (w : Witness T δ B i) (xs : Args T σ δ i) :
    check M D eqs test w = some xs ↔ ∃ v, forget D v = w ∧ verify M D eqs v = some xs :=
  ⟨reconstruct M D eqs test hc (fun k ρ f h => (ht k ρ f h).mp) w,
    fun ⟨v, e, ok⟩ => e ▸ project M D eqs test (fun k ρ f h => (ht k ρ f h).mpr) v ok⟩

end Silmaril.Logic.Lem.Indreln.Generation.Mapped
