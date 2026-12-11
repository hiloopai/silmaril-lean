module

public import Silmaril.Logic.Lem.Indreln.Defs
public import Silmaril.Semantics.Domain.Parameterized.Thms
public import Silmaril.Semantics.Domain.ScottInduction
import Silmaril.Proofs.Logic.Lem.Indreln.Positive

/-! # Simultaneous least semantics and rule induction -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln

open Core Silmaril.Semantics Silmaril.Semantics.Domain.Parameterized

variable {T : TypeModel} {n m d : Nat} {F : Fragment} {σ : Signature n m} {Γ : Ctx n d}
  (M : Model F) (δ : TyEnv n)

theorem Premise.monotone (p : Premise F σ Γ) (ρ : Env δ Γ) :
    Monotone (fun X => p.holds M δ X ρ) :=
  Proofs.mono M δ p ρ

theorem consequences_mono :
    Monotone (fun z : Set (Rule F σ) × Relations T σ δ => consequences M δ z.1 z.2) :=
  Proofs.consequences_mono M δ

/-- All rules read the same approximation, including calls across predicates. -/
def body : Set (Rule F σ) × Relations T σ δ →o Relations T σ δ :=
  ⟨fun z => consequences M δ z.1 z.2, consequences_mono M δ⟩

theorem continuous_body : ScottContinuous (body (σ := σ) M δ) := Proofs.continuous M δ

theorem continuous_solution : ScottContinuous (lfp (body (σ := σ) M δ)) :=
  scottContinuous_lfp _ (continuous_body M δ)

theorem prefixed_iff (rs : Set (Rule F σ)) (X : Relations T σ δ) :
    consequences M δ rs X ≤ X ↔ ∀ r ∈ rs, r.closed M δ X :=
  Proofs.prefixed_iff M δ rs X

namespace Block

variable (B : Block F σ)

def ruleSet : Set (Rule F σ) := {r | r ∈ B.rules}

def denotes : Relations T σ δ := lfp (body M δ) B.ruleSet

def Closed (X : Relations T σ δ) : Prop := ∀ r ∈ B.rules, r.closed M δ X

theorem unfold : consequences M δ B.ruleSet (B.denotes M δ) = B.denotes M δ :=
  lfp_unfold (body M δ) B.ruleSet

theorem closed_denotes : B.Closed M δ (B.denotes M δ) :=
  (prefixed_iff M δ _ _).mp (B.unfold M δ).le

/-- Simultaneous rule induction. Give one invariant per relation and check
each clause under every assignment of its universally quantified locals. -/
theorem induction {X : Relations T σ δ} (h : B.Closed M δ X) : B.denotes M δ ≤ X :=
  lfp_le (body M δ) ((prefixed_iff M δ _ X).mpr h)

/-- Each recursive hypothesis carries both membership and the invariant. -/
theorem strong_induction {X : Relations T σ δ}
    (h : ∀ r ∈ B.rules, ∀ ρ, r.premise.holds M δ (B.denotes M δ ⊓ X) ρ →
      (r.head.fact M δ ρ).holds X) : B.denotes M δ ≤ X := by
  apply le_trans (B.induction M δ (X := B.denotes M δ ⊓ X) ?_) inf_le_right
  exact fun r hr ρ hp => ⟨B.closed_denotes M δ r hr ρ
    (r.premise.monotone M δ ρ inf_le_left hp), h r hr ρ hp⟩

theorem isLeast : IsLeast {X | B.Closed M δ X} (B.denotes M δ) :=
  ⟨B.closed_denotes M δ, fun _ => B.induction M δ⟩

theorem mem_iff (i : Fin m) (xs : Args T σ δ i) :
    xs ∈ B.denotes M δ i ↔ ∀ X, B.Closed M δ X → xs ∈ X i :=
  ⟨fun h _ hX => B.induction M δ hX i h, fun h => h _ (B.closed_denotes M δ)⟩

theorem continuous_consequences : ScottContinuous (consequences M δ B.ruleSet) :=
  ((ScottContinuous.const B.ruleSet).prodMk ScottContinuous.id).comp (continuous_body M δ)

theorem chainClosed : Domain.ChainClosed {X | B.Closed M δ X} := by
  have h := Domain.ChainClosed.preimage
    ((B.continuous_consequences M δ).prodMk ScottContinuous.id).ωScottContinuous Domain.ChainClosed.le
  exact fun c hc => (prefixed_iff M δ B.ruleSet _).mp
    (h c (fun i => (prefixed_iff M δ B.ruleSet _).mpr (hc i)))

/-- Scott admissibility additionally requires closure of the empty family.
A rule enabled without any recursive facts prevents this. -/
theorem admissible_iff :
    Domain.Admissible {X | B.Closed M δ X} ↔
      ∀ r ∈ B.rules, ∀ ρ, ¬ r.premise.holds M δ ⊥ ρ :=
  ⟨fun h => h.1, fun h => ⟨h, B.chainClosed M δ⟩⟩

/-- Every derived fact appears after finitely many simultaneous unfoldings. -/
theorem denotes_eq_iSup :
    B.denotes M δ = ⨆ k : ℕ, (consequences M δ B.ruleSet)^[k] ⊥ :=
  fixedPoints.lfp_eq_sSup_iterate (OrderHom.curry (body M δ) B.ruleSet)
    (B.continuous_consequences M δ).ωScottContinuous

end Block
end Silmaril.Logic.Lem.Indreln
