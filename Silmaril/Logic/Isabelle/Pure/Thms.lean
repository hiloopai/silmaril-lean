module

public import Silmaril.Logic.Isabelle.Pure.Defs
import Silmaril.Proofs.Logic.Isabelle.Pure.Deduction

@[expose] public section

namespace Silmaril.Logic.Isabelle.Pure

open CategoryTheory HOLLight Institution
open Institution.Metatheory (HolSig)

universe u

variable {S T : HolSig} {Γ : List Ty} {p : Formula}

/-- Substitute object terms for the ambient indices, lifting at every binder. -/
theorem Formula.WellFormed.subst {Δ : List Ty} (hp : p.WellFormed S Γ) (σ : Nat → Tm)
    (hσ : ∀ i B, Γ[i]? = some B → B.WellFormed S.sig.tyOps → HasType S.sig Δ (σ i) B) :
    (p.subst σ).WellFormed S Δ :=
  Proofs.Logic.Isabelle.Pure.subst_wellFormed hp σ hσ

/-- Substitution preserves satisfaction when the replacements realize the source valuation. -/
theorem holds_subst_iff {Δ : List Ty} {M : Model.{u} S} {ρ : TypeValuation.{u}}
    {ν : FreeEnv M.object ρ} {π : Nat → Prop} (hp : p.WellFormed S Γ) (σ : Nat → Tm)
    (η : BoundEnv M.object ρ Γ) (ξ : BoundEnv M.object ρ Δ)
    (hs : ∀ i B (hi : Γ[i]? = some B), B.WellFormed S.sig.tyOps →
      Eval M.object ρ ν ξ (σ i) B (η i B hi)) :
    Holds M ρ ν π ξ (p.subst σ) ↔ Holds M ρ ν π η p :=
  Proofs.Logic.Isabelle.Pure.holds_subst_iff hp σ η ξ hs

theorem Formula.WellFormed.of_le (h : S ≤ T) (hp : p.WellFormed S Γ) :
    p.WellFormed T Γ :=
  Proofs.Logic.Isabelle.Pure.wellFormed_of_le h hp

/-- Extension of the signature preserves the entire syntax tree. -/
def Sentence.map (h : S ≤ T) (φ : Sentence S) : Sentence T :=
  ⟨φ.val, φ.property.of_le h⟩

/-- Satisfaction is invariant at every valuation, including under nested binders. -/
theorem holds_reduct_iff (h : S ≤ T) (M : Model.{u} T)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M.object ρ) (π : Nat → Prop)
    (η : BoundEnv M.object ρ Γ) (hp : p.WellFormed S Γ) :
    Holds (M.reduct h) ρ ν π η p ↔ Holds M ρ ν π η p :=
  Proofs.Logic.Isabelle.Pure.holds_reduct_iff h M ρ ν π η hp

def corridor (h : S ≤ T) : room.{u} S ⟶ room.{u} T where
  sen := Sentence.map h
  mod := Discrete.functor fun M => Discrete.mk (Model.reduct h M)
  sat M φ := forall_congr' fun ρ => forall_congr' fun ν => forall_congr' fun π =>
    (holds_reduct_iff h M.as ρ ν π BoundEnv.empty φ.property).symm

/-- The base institution over prefix extensions of the object signature. -/
def inst : HolSig ⥤ Room.{0, u + 1, u + 1} where
  obj := room
  map σ := corridor σ.le
  map_id _ := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)
  map_comp _ _ := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)

variable {E : Set (Sentence S)} {H : List Formula}

theorem Derives.wellFormed (d : Derives E Γ H p) : p.WellFormed S Γ :=
  Proofs.Logic.Isabelle.Pure.wellFormed d

/-- Global axioms may be replaced by proofs in an extended signature. -/
theorem Derives.map_cut (d : Derives E Γ H p) (h : S ≤ T) {F : Set (Sentence T)}
    (he : ∀ φ ∈ E, Derives F [] [] φ.val) : Derives F Γ H p :=
  Proofs.Logic.Isabelle.Pure.map_cut h he d

/-- Rules can change the bound environment but keep all free parameters fixed.
For this valuation, global leaves only need to hold in the empty bound environment. -/
theorem Derives.sound_at (d : Derives E Γ H p) (M : Model.{u} S)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M.object ρ) (π : Nat → Prop)
    (hE : ∀ φ ∈ E, Holds M ρ ν π BoundEnv.empty φ.val)
    (η : BoundEnv M.object ρ Γ) (hH : ∀ q ∈ H, Holds M ρ ν π η q) :
    Holds M ρ ν π η p :=
  Proofs.Logic.Isabelle.Pure.sound_at d M ρ ν π hE η hH

/-- The model validates the global axioms at all valuations. Local hypotheses
need hold only at the valuation of the conclusion. -/
theorem Derives.sound (d : Derives E Γ H p) (M : Model.{u} S)
    (hM : ∀ φ ∈ E, Valid M φ) (ρ : TypeValuation.{u}) (ν : FreeEnv M.object ρ)
    (π : Nat → Prop) (η : BoundEnv M.object ρ Γ) (hH : ∀ q ∈ H, Holds M ρ ν π η q) :
    Holds M ρ ν π η p :=
  d.sound_at M ρ ν π (fun φ he => hM φ he ρ ν π) η hH

end Silmaril.Logic.Isabelle.Pure
