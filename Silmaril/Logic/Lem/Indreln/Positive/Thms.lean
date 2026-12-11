module

public import Silmaril.Logic.Lem.Indreln.Positive.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Closure

/-! # Least predicates and simultaneous rule induction -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive

open Core Binders
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  (M : Model F) (δ : TyEnv n) (rs : List (Clause F σ))

/-- Sufficient when heads stay fixed as the candidate grows. The least
model also admits direct proofs of monotonicity of the group. -/
theorem monotone_of
    (on : ∀ r ∈ rs, ∀ ρ, Monotone (fun X => r.enabled M δ X ρ))
    (same : ∀ r ∈ rs, ∀ ρ X Y, X ≤ Y → r.enabled M δ X ρ → r.result M δ X ρ = r.result M δ Y ρ) :
    Monotone (consequences M δ rs) :=
  Proofs.monotone_of M δ rs on same

theorem prefixed_iff (X : Relations T σ δ) : consequences M δ rs X ≤ X ↔ Closed M δ rs X :=
  Proofs.prefixed_iff M δ rs X

variable (mono : Monotone (consequences M δ rs))

theorem unfold : consequences M δ rs (denotes M δ rs mono) = denotes M δ rs mono :=
  OrderHom.map_lfp ⟨_, mono⟩

theorem closed_denotes : Closed M δ rs (denotes M δ rs mono) :=
  (prefixed_iff M δ rs _).mp (unfold M δ rs mono).le

theorem induction {X : Relations T σ δ} (h : Closed M δ rs X) :
    denotes M δ rs mono ≤ X :=
  OrderHom.lfp_le ⟨_, mono⟩ ((prefixed_iff M δ rs X).mpr h)

/-- Check all rule conclusions with the recursive predicates restricted
to facts already in the least model and satisfying the invariant. -/
theorem strong_induction {X : Relations T σ δ}
    (h : consequences M δ rs (denotes M δ rs mono ⊓ X) ≤ X) :
    denotes M δ rs mono ≤ X :=
  le_trans (OrderHom.lfp_le ⟨_, mono⟩
    (le_inf ((mono inf_le_left).trans (unfold M δ rs mono).le) h)) inf_le_right

theorem isLeast : IsLeast {X | Closed M δ rs X} (denotes M δ rs mono) :=
  ⟨closed_denotes M δ rs mono, fun _ => induction M δ rs mono⟩

theorem mem_iff (i : Fin m) (xs : Args T σ δ i) :
    xs ∈ denotes M δ rs mono i ↔ ∀ X, Closed M δ rs X → xs ∈ X i :=
  ⟨fun h _ closed => induction M δ rs mono closed i h, fun h => h _ (closed_denotes M δ rs mono)⟩

theorem model_rel (h : ∀ δ, Monotone (consequences M δ rs)) (i : Fin m) (xs : Args T σ δ i) :
    applyPred (σ i).types (model M rs h _ (.rel i) δ) xs = true ↔ xs ∈ denotes M δ rs (h δ) i := by
  change xs ∈ relations (characteristic (denotes M δ rs (h δ))) i ↔ _
  rw [relations_characteristic]

end Silmaril.Logic.Lem.Indreln.Positive
