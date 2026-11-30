module

public import Silmaril.Logic.Smt.NelsonOppen.Classic.Defs

public section

namespace Silmaril.Proofs.Logic.Smt.NelsonOppen.Classic

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Smt.NelsonOppen.StableInfinite

variable {Sg : FOL.Signature}

private def extend (M : FOL.Structure Sg) (point : ∀ s, M.carrier s) : FOL.Structure Sg where
  carrier s := M.carrier s ⊕ ℕ
  op o xs := .inl (M.op o (fun i => (xs i).elim id (fun _ => point _)))
  rel r xs := M.rel r (fun i => (xs i).elim id (fun _ => point _))

private theorem eval_extend {k : Nat} {Γ : Fin k → Sg.S} (M : FOL.Structure Sg)
    (point : ∀ s, M.carrier s) (ρ : ∀ i, M.carrier (Γ i))
    {s : Sg.S} (t : EQ.Term Sg.toSignature Γ s) :
    t.eval (extend M point).toAlgebra (fun i => .inl (ρ i)) =
      Sum.inl (t.eval M.toAlgebra ρ) := by
  induction t with
  | var => rfl
  | app o args ih =>
    change Sum.inl (M.op o (fun i => ((args i).eval (extend M point).toAlgebra
      (fun j => .inl (ρ j))).elim id (fun _ => point _))) = _
    simp only [ih, Sum.elim_inl, id_eq, EQ.Term.eval]

private theorem holds_extend {k : Nat} {Γ : Fin k → Sg.S} (M : FOL.Structure Sg)
    (point : ∀ s, M.carrier s) (ρ : ∀ i, M.carrier (Γ i)) (φ : FOL.Formula Sg Γ)
    (hq : QuantifierFree φ) :
    φ.Holds (extend M point) (fun i => .inl (ρ i)) ↔ φ.Holds M ρ := by
  induction φ with
  | eq t u =>
    simp only [FOL.Formula.Holds, eval_extend]
    exact Sum.inl_injective.eq_iff
  | rel r args =>
    change M.rel r (fun i => ((args i).eval (extend M point).toAlgebra
      (fun j => .inl (ρ j))).elim id (fun _ => point _)) ↔ _
    simp only [eval_extend, Sum.elim_inl, id_eq, FOL.Formula.Holds]
  | tt => rfl
  | not φ ih => exact not_congr (ih ρ hq)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ ρ hq.1) (ihψ ρ hq.2)
  | all => exact False.elim hq

theorem stablyInfinite_empty [Subsingleton Sg.S] (s : Sg.S) :
    StablyInfinite s (∅ : Set (FOL.Sentence Sg)) := by
  intro k Γ Φ hq hsat
  obtain ⟨M, ρ, ⟨x⟩, _, hΦ⟩ := hsat
  let point (t : Sg.S) : M.carrier t := Subsingleton.elim s t ▸ x
  have inf : Infinite ((extend M point).carrier s) :=
    Infinite.of_injective Sum.inr Sum.inr_injective
  exact ⟨extend M point, fun i => .inl (ρ i), inf, fun _ h => h.elim,
    fun φ hφ => (holds_extend M point ρ φ (hq φ hφ)).2 (hΦ φ hφ)⟩

end Silmaril.Proofs.Logic.Smt.NelsonOppen.Classic
