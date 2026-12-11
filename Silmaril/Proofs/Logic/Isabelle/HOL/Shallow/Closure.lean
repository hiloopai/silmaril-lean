module

public import Silmaril.Logic.Isabelle.HOL.Shallow.Defs

public section

namespace Silmaril.Logic.Isabelle.HOL.Shallow.Proofs

open HOLLight
open Institution.Metatheory (HolSig)

universe u
variable {S : HolSig} {Γ : List Ty} {p : Pure.Formula}

theorem close_wf (hg : ∀ A ∈ Γ, A.WellFormed S.sig.tyOps) (hp : p.WellFormed S Γ) :
    (close Γ p).WellFormed S [] := by
  induction Γ generalizing p with
  | nil => exact hp
  | cons a Γ ih =>
    exact ih (fun A h => hg A (.tail _ h)) (p := .all a p) ⟨hg a (.head _), hp⟩

variable (M : Pure.Model.{u} S) (ρ : TypeValuation.{u}) (ν : FreeEnv M.object ρ) (π : Nat → Prop)

theorem holds_close (Γ : List Ty) (p : Pure.Formula) :
    Pure.Holds M ρ ν π BoundEnv.empty (close Γ p) ↔
    ∀ η : BoundEnv M.object ρ Γ, Pure.Holds M ρ ν π η p := by
  induction Γ generalizing p with
  | nil =>
    refine ⟨fun h η => ?_, fun h => h _⟩
    have e : η = BoundEnv.empty := by funext i A hi; simp at hi
    rw [e]; exact h
  | cons a Γ ih =>
    change Pure.Holds M ρ ν π BoundEnv.empty (close Γ (.all a p)) ↔ _
    rw [ih]
    refine ⟨fun h η => ?_, fun h η x => h (η.extend x)⟩
    let tail : BoundEnv M.object ρ Γ := fun i A hi => η (i + 1) A hi
    have e : tail.extend (η 0 a rfl) = η := by
      funext i A hi
      cases i with
      | zero => cases Option.some.inj hi; rfl
      | succ i => rfl
    rw [← e]; exact h tail (η 0 a rfl)

end Silmaril.Logic.Isabelle.HOL.Shallow.Proofs
