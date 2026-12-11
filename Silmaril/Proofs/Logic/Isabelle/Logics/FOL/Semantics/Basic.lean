module

public import Silmaril.Logic.Isabelle.Logics.FOL.Semantics.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Semantics

open Silmaril.Logic.Isabelle.Logics.FOL Silmaril.Logic.Institution.Examples

universe u

variable (M : Model) {k m : ℕ}

theorem eval_rename (η : Fin m → M.carrier) (ρ : Fin k → Fin m) (t : Term k) :
    eval M η (t.rename ρ) = eval M (η ∘ ρ) t := by
  induction t <;> simp [eval, UFOL.Term.rename, *]

theorem eval_shift (η : Fin k → M.carrier) (x : M.carrier) (t : Term k) :
    eval M (Fin.cons x η) t.shift = eval M η t := by
  rw [UFOL.Term.shift, eval_rename]; rfl

theorem eval_subst (η : Fin m → M.carrier) (σ : Fin k → Term m) (t : Term k) :
    eval M η (t.subst σ) = eval M (fun i => eval M η (σ i)) t := by
  induction t <;> simp [eval, UFOL.Term.subst, *]

private theorem eval_lift (η : Fin m → M.carrier) (σ : Fin k → Term m) (x : M.carrier) :
    (fun i => eval M (Fin.cons x η) (UFOL.liftSubst σ i)) =
      Fin.cons x (fun i => eval M η (σ i)) := by
  funext i
  exact Fin.cases rfl (fun j => eval_shift M η x (σ j)) i

theorem holds_subst (η : Fin m → M.carrier) (σ : Fin k → Term m) (P : Formula k) :
    holds M η (P.subst σ) ↔ holds M (fun i => eval M η (σ i)) P := by
  induction P generalizing m <;> simp [Formula.subst, holds, eval_subst, eval_lift, *]

theorem holds_shift (η : Fin k → M.carrier) (x : M.carrier) (P : Formula k) :
    holds M (Fin.cons x η) P.shift ↔ holds M η P := by
  rw [Formula.shift, holds_subst]; rfl

theorem holds_inst (η : Fin k → M.carrier) (P : Formula (k + 1)) (t : Term k) :
    holds M η (P.inst t) ↔ holds M (Fin.cons (eval M η t) η) P := by
  rw [Formula.inst, holds_subst]
  have he : (fun i => eval M η (Fin.cases t UFOL.Term.var i)) =
      Fin.cons (eval M η t) η := funext (Fin.cases rfl fun _ => rfl)
  rw [he]

theorem eval_ufol (N : UFOL.Structure signature) (η : Fin k → N.carrier) (t : Term k) :
    eval (models N) η t = t.eval N η := by
  induction t with
  | var => rfl
  | app o ts ih => exact congrArg (N.op o) (funext ih)

theorem holds_toUFOL (N : UFOL.Structure signature) (η : Fin k → N.carrier) (P : Formula k) :
    P.toUFOL.Holds N η ↔ holds (models N) η P := by
  induction P
  case imp P Q hi hj =>
    simp only [Formula.toUFOL, holds]
    split
    · rename_i hq
      have := Q.isBot_iff.mp hq
      subst Q
      split
      · rename_i hp
        have := P.isBot_iff.mp hp
        subst P
        simp [UFOL.Formula.Holds, holds]
      · simp [UFOL.Formula.Holds, hi, holds]
    · simp [UFOL.Formula.Holds, hi, hj]
  all_goals simp [Formula.toUFOL, UFOL.Formula.Holds, holds, eval_ufol, *]
  all_goals tauto

theorem holds_ofUFOL (N : UFOL.Structure signature) (η : Fin k → N.carrier)
    (P : UFOL.Formula signature k) :
    holds (models N) η (Formula.ofUFOL P) ↔ P.Holds N η := by
  induction P <;> simp [Formula.ofUFOL, Formula.neg, UFOL.Formula.Holds, holds, eval_ufol, *]
  case all P ih => exact forall_congr' (fun x => ih (Fin.cons x η))
  all_goals rfl

theorem validIn_toUFOL (N : UFOL.Structure signature) (j : Seq) :
    j.toUFOL.ValidIn N ↔ j.ValidIn (models N) := by
  obtain ⟨k, Γ, P⟩ := j
  change (∀ η, (∀ Q ∈ Γ.map Formula.toUFOL, Q.Holds N η) → P.toUFOL.Holds N η) ↔
    ∀ η : Fin k → N.carrier, (∀ Q ∈ Γ, holds (models N) η Q) → holds (models N) η P
  simp only [List.forall_mem_map, holds_toUFOL]

theorem locallySound : system.LocallySound Seq.ValidIn.{u} := by
  intro M r ps j hr hs
  cases hr <;> simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hs <;> intro η hΓ
  case hyp h => exact hΓ _ h
  case weaken h => exact hs η (fun P hp => hΓ P (h hp))
  case refl => rfl
  case subst P =>
    have he := hs.1 η hΓ
    change eval M η _ = eval M η _ at he
    exact (holds_inst M η P _).2 (he ▸ (holds_inst M η P _).1 (hs.2 η hΓ))
  case conjI => exact ⟨hs.1 η hΓ, hs.2 η hΓ⟩
  case conjunct1 => exact (hs η hΓ).1
  case conjunct2 => exact (hs η hΓ).2
  case disjI1 => exact Or.inl (hs η hΓ)
  case disjI2 => exact Or.inr (hs η hΓ)
  case disjE =>
    rcases hs.1 η hΓ with h | h
    · exact hs.2.1 η (List.forall_mem_cons.mpr ⟨h, hΓ⟩)
    · exact hs.2.2 η (List.forall_mem_cons.mpr ⟨h, hΓ⟩)
  case impI => exact fun h => hs η (List.forall_mem_cons.mpr ⟨h, hΓ⟩)
  case mp => exact hs.1 η hΓ (hs.2 η hΓ)
  case falseE => exact False.elim (hs η hΓ)
  case allI =>
    intro x
    apply hs (Fin.cons x η)
    simpa only [List.forall_mem_map, holds_shift] using hΓ
  case spec t => exact (holds_inst M η _ t).2 (hs η hΓ _)
  case exI t => exact ⟨_, (holds_inst M η _ t).1 (hs η hΓ)⟩
  case exE =>
    obtain ⟨x, hx⟩ := hs.1 η hΓ
    apply (holds_shift M η x _).1
    apply hs.2 (Fin.cons x η)
    exact List.forall_mem_cons.mpr ⟨hx, by simpa only [List.forall_mem_map, holds_shift] using hΓ⟩
  case classical =>
    by_contra hn
    exact hn (hs η (List.forall_mem_cons.mpr ⟨hn, hΓ⟩))

end Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Semantics
