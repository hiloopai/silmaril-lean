module

public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Defs

public section

namespace Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge

open Silmaril.Logic.Institution.Examples Silmaril.Logic.Smt.NelsonOppen.UfliaBridge
open Silmaril.Logic.Smt

variable {U : Type} {A : Uflia.Signature U}

theorem apply_translateOperation (M : Uflia.Model A)
    {n : Nat} {inputs : Fin n → Uflia.SortCode U} {output : Uflia.SortCode U}
    (o : Uflia.Operation A n inputs output)
    (args : ∀ i, M.carriers.value (inputs i)) :
    (toFOLModel M).op (translateOperation o) args = M.apply o args := by
  cases o <;> rfl

theorem eval_translateTerm (M : Uflia.Model A) {s : Uflia.SortCode U} (t : Uflia.Term A s) :
    (translateTerm t).eval (toFOLModel M).toAlgebra (fun i => i.elim0) = M.eval t := by
  induction t with
  | var i => exact i.elim0
  | app o args ih =>
    change (toFOLModel M).op (translateOperation o)
      (fun i => (translateTerm (args i)).eval (toFOLModel M).toAlgebra (fun i => i.elim0)) =
      M.apply o (fun i => M.eval (args i))
    exact (apply_translateOperation M o _).trans (congrArg (M.apply o) (funext ih))

theorem holds_translateAssertion (M : Uflia.Model A) (φ : Uflia.Formula A) :
    (translateAssertion φ).toSentence.Holds (toFOLModel M) ↔ M.Holds φ := by
  change (translateTerm φ).eval (toFOLModel M).toAlgebra (fun i => i.elim0) =
    (translateTerm (Uflia.Term.boolean true : Uflia.Formula A)).eval
      (toFOLModel M).toAlgebra (fun i => i.elim0) ↔ M.eval φ = true
  rw [eval_translateTerm, eval_translateTerm]
  rfl

theorem models_query_iff (M : Uflia.Model A) (Γ : Uflia.Problem A) :
    toFOLModel M ∈ (FOL.room (language A).toFOL).modelsOf (query Γ) ↔ Γ.Holds M := by
  constructor
  · intro h φ hφ
    exact (holds_translateAssertion M φ).1 (h _ ⟨φ, hφ, rfl⟩)
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact (holds_translateAssertion M φ).2 (h φ hφ)

theorem exists_model_of_isStandard {N : FOL.Structure (language A).toFOL}
    (h : IsStandard N) : ∃ M : Uflia.Model A, toFOLModel M = N := by
  obtain ⟨C, hright⟩ := h
  obtain ⟨⟨carrier, op⟩, rel⟩ := N
  have hc : carrier = C.value := congrArg (fun N => N.carrier) hright
  subst carrier
  let M : Uflia.Model A := ⟨C, fun o args => op (.inl o) args⟩
  refine ⟨M, ?_⟩
  have hrightOp :
      (fun n inputs output (o : Builtin U n inputs output) args => op (.inr o) args) =
        (fun n inputs output o args =>
          Uflia.Model.apply (emptyModel C) (n := n) (inputs := inputs) (output := output) o args) := by
    have hAlgebra := congrArg FOL.Structure.toAlgebra hright
    injection hAlgebra
  have hop : (fun n w s o args => (toFOLModel M).op (n := n) (w := w) (s := s) o args) =
      (fun n w s o args => @op n w s o args) := by
    funext n inputs output o args
    cases o with
    | inl o => rfl
    | inr o => exact (congrArg (fun f => f n inputs output o args) hrightOp).symm
  have hrel : (fun n w r args => (toFOLModel M).rel (n := n) (w := w) r args) =
      (fun n w r args => @rel n w r args) := by
    funext n inputs r args
    rcases r with r | r <;> exact r.elim
  exact congrArg₂ (fun ops rels =>
    (⟨⟨C.value, fun {n w s} => ops n w s⟩, fun {n w} => rels n w⟩ :
      FOL.Structure (language A).toFOL)) hop hrel

theorem sat_iff_exists_standard_model (Γ : Uflia.Problem A) :
    Γ.Sat ↔ ∃ N : FOL.Structure (language A).toFOL,
      IsStandard N ∧ N ∈ (FOL.room (language A).toFOL).modelsOf (query Γ) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨toFOLModel M, ⟨M.carriers, rfl⟩, (models_query_iff M Γ).2 hM⟩
  · rintro ⟨N, hStd, hN⟩
    obtain ⟨M, rfl⟩ := exists_model_of_isStandard hStd
    exact ⟨M, (models_query_iff M Γ).1 hN⟩

theorem unsat_of_query_with_builtin_theory_unsat {Γ : Uflia.Problem A}
    (T : Set (FOL.Sentence (builtinLanguage U).toFOL))
    (valid : ∀ C : Uflia.Carriers U, builtinStructure C ∈ (FOL.room (builtinLanguage U).toFOL).modelsOf T)
    (h : ¬ ∃ N, N ∈ (FOL.room (language A).toFOL).modelsOf
      (query Γ ∪ FOL.Sentence.map ((ufLanguage A).inr (builtinLanguage U)) '' T)) : Γ.Unsat := by
  rintro ⟨M, hM⟩
  refine h ⟨toFOLModel M, ?_⟩
  intro φ hφ
  rcases hφ with hφ | ⟨ψ, hψ, rfl⟩
  · exact (models_query_iff M Γ).2 hM φ hφ
  · exact (FOL.Sentence.holds_map ((ufLanguage A).inr (builtinLanguage U)) (toFOLModel M) ψ).2
      (valid M.carriers ψ hψ)

end Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge
