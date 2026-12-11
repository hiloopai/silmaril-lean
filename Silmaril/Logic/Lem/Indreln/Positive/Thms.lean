module

public import Silmaril.Logic.Lem.Indreln.Positive.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Closure
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Finite

/-! # Least predicates and simultaneous rule induction -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive

open Core Binders
section Inputs
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  {I : Telescope n} (M : Model F) (δ : TyEnv n) (ds : Env δ I.types) (rs : List (Clause F σ I))

/-- Sufficient when heads stay fixed as the candidate grows. The least
model also admits direct proofs of monotonicity of the group. -/
theorem monotoneAt_of
    (on : ∀ r ∈ rs, ∀ ρ, Monotone (fun X => r.enabledAt M δ ds X ρ))
    (same : ∀ r ∈ rs, ∀ ρ X Y, X ≤ Y → r.enabledAt M δ ds X ρ → r.resultAt M δ ds X ρ = r.resultAt M δ ds Y ρ) :
    Monotone (consequencesAt M δ ds rs) :=
  Proofs.monotoneAt_of M δ ds rs on same

theorem prefixedAt_iff (X : Relations T σ δ) : consequencesAt M δ ds rs X ≤ X ↔ ClosedAt M δ ds rs X :=
  Proofs.prefixedAt_iff M δ ds rs X

variable (mono : Monotone (consequencesAt M δ ds rs))

theorem unfoldAt : consequencesAt M δ ds rs (denotesAt M δ ds rs mono) = denotesAt M δ ds rs mono :=
  OrderHom.map_lfp ⟨_, mono⟩

theorem closed_denotesAt : ClosedAt M δ ds rs (denotesAt M δ ds rs mono) :=
  (prefixedAt_iff M δ ds rs _).mp (unfoldAt M δ ds rs mono).le

theorem inductionAt {X : Relations T σ δ} (h : ClosedAt M δ ds rs X) :
    denotesAt M δ ds rs mono ≤ X :=
  OrderHom.lfp_le ⟨_, mono⟩ ((prefixedAt_iff M δ ds rs X).mpr h)

theorem isLeastAt : IsLeast {X | ClosedAt M δ ds rs X} (denotesAt M δ ds rs mono) :=
  ⟨closed_denotesAt M δ ds rs mono, fun _ => inductionAt M δ ds rs mono⟩

theorem memAt_iff (i : Fin m) (xs : Args T σ δ i) :
    xs ∈ denotesAt M δ ds rs mono i ↔ ∀ X, ClosedAt M δ ds rs X → xs ∈ X i :=
  ⟨fun h _ closed => inductionAt M δ ds rs mono closed i h, fun h => h _ (closed_denotesAt M δ ds rs mono)⟩

end Inputs

variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  (M : Model F) (δ : TyEnv n) (rs : List (Clause F σ))

/-- Sufficient when heads stay fixed as the candidate grows. The least
model also admits direct proofs of monotonicity of the group. -/
theorem monotone_of
    (on : ∀ r ∈ rs, ∀ ρ, Monotone (fun X => r.enabled M δ X ρ))
    (same : ∀ r ∈ rs, ∀ ρ X Y, X ≤ Y → r.enabled M δ X ρ → r.result M δ X ρ = r.result M δ Y ρ) :
    Monotone (consequences M δ rs) :=
  monotoneAt_of M δ (fun i => i.elim0) rs on same

theorem prefixed_iff (X : Relations T σ δ) : consequences M δ rs X ≤ X ↔ Closed M δ rs X :=
  prefixedAt_iff M δ (fun i => i.elim0) rs X

variable (mono : Monotone (consequences M δ rs))

theorem unfold : consequences M δ rs (denotes M δ rs mono) = denotes M δ rs mono :=
  unfoldAt M δ (fun i => i.elim0) rs mono

theorem closed_denotes : Closed M δ rs (denotes M δ rs mono) :=
  closed_denotesAt M δ (fun i => i.elim0) rs mono

theorem induction {X : Relations T σ δ} (h : Closed M δ rs X) :
    denotes M δ rs mono ≤ X :=
  inductionAt M δ (fun i => i.elim0) rs mono h

/-- Check all rule conclusions with the recursive predicates restricted
to facts already in the least model and satisfying the invariant. -/
theorem strong_induction {X : Relations T σ δ}
    (h : consequences M δ rs (denotes M δ rs mono ⊓ X) ≤ X) :
    denotes M δ rs mono ≤ X :=
  le_trans (OrderHom.lfp_le ⟨_, mono⟩
    (le_inf ((mono inf_le_left).trans (unfold M δ rs mono).le) h)) inf_le_right

theorem isLeast : IsLeast {X | Closed M δ rs X} (denotes M δ rs mono) :=
  isLeastAt M δ (fun i => i.elim0) rs mono

theorem mem_iff (i : Fin m) (xs : Args T σ δ i) :
    xs ∈ denotes M δ rs mono i ↔ ∀ X, Closed M δ rs X → xs ∈ X i :=
  memAt_iff M δ (fun i => i.elim0) rs mono i xs

theorem model_rel (h : ∀ δ, Monotone (consequences M δ rs)) (i : Fin m) (xs : Args T σ δ i) :
    applyPred (σ i).types (model M rs h _ (.rel i) δ) xs = true ↔ xs ∈ denotes M δ rs (h δ) i := by
  change xs ∈ relations (characteristic (denotes M δ rs (h δ))) i ↔ _
  rw [relations_characteristic]

/-- Leastness among the closed families at every type assignment
uniquely determines the curried interpretation of every member. -/
theorem model_iff (h : ∀ δ, Monotone (consequences M δ rs)) (N : Model (declarations σ)) :
    (∀ δ, IsLeast {X | Closed M δ rs X} (relations (fun i => N _ (.rel i) δ))) ↔ N = model M rs h :=
  ⟨fun least => Proofs.eq_model M rs h N (fun δ => (least δ).unique (isLeast M δ rs (h δ))),
    fun eq δ => by rw [eq]; simpa only [model, relations_characteristic] using isLeast M δ rs (h δ)⟩

variable (B : Block F σ)

/-- Agreement on every candidate, before taking fixed points. -/
theorem consequences_ofRule :
    consequences (Compile.model M) δ (B.rules.map ofRule) = Indreln.consequences M δ B.ruleSet :=
  Proofs.consequences_ofRule M δ B

theorem monotone_ofRule : Monotone (consequences (Compile.model M) δ (B.rules.map ofRule)) := by
  rw [consequences_ofRule]
  exact (OrderHom.curry (body M δ) B.ruleSet).monotone

theorem denotes_ofRule :
    denotes (Compile.model M) δ (B.rules.map ofRule) (monotone_ofRule M δ B) = B.denotes M δ := by
  apply congrArg OrderHom.lfp
  exact OrderHom.ext _ _ (consequences_ofRule M δ B)

theorem model_ofRule :
    model (Compile.model M) (B.rules.map ofRule) (fun δ => monotone_ofRule M δ B) =
      (Compile.definitions B).model (Compile.model M) := by
  funext s c
  cases c with | rel i => funext δ; simp only [model, Definitions.model, Compile.definitions,
    denotes_ofRule, Compile.value_eq]

end Silmaril.Logic.Lem.Indreln.Positive
