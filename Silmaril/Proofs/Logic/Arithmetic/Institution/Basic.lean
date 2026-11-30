module

public import Silmaril.Logic.Arithmetic.Institution.Defs
public import Silmaril.Logic.ArithmeticToSecondOrder.Semantics

@[expose] public section

namespace Silmaril.Proofs.Logic.Arithmetic.Institution

open Silmaril.Logic.Arithmetic Silmaril.Logic.Arithmetic.Institution
open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.ArithmeticToSecondOrder

theorem presburgerTerm_eval {n : ℕ} (t : UFOL.Term Buchi.presburgerSignature n)
    (e : Assignment n) : (presburgerTerm t).eval e = t.eval Buchi.presburgerModel e := by
  induction t with
  | var => rfl
  | app o args ih =>
    cases o with
    | zero | one => rfl
    | add => exact congrArg₂ Nat.add (ih 0) (ih 1)

theorem presburgerFormula_eval {n : ℕ} (p : UFOL.Formula Buchi.presburgerSignature n)
    (e : Assignment n) : (presburgerFormula p).eval e ↔ p.Holds Buchi.presburgerModel e := by
  induction p with
  | eq s t =>
    simp only [presburgerFormula, Formula.eval, UFOL.Formula.Holds,
      presburgerTerm_eval]
    exact Iff.rfl
  | rel r _ => exact nomatch r
  | tt => simp [presburgerFormula, Formula.eval, UFOL.Formula.Holds]
  | not _ ih => exact not_congr (ih e)
  | and _ _ ihp ihq => exact and_congr (ihp e) (ihq e)
  | all p ih =>
    refine forall_congr' fun x => (ih (extend e x)).trans ?_
    have he : extend e x = Fin.cons x e := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [extend]
    exact congrArg (p.Holds Buchi.presburgerModel) he |>.to_iff

theorem compile_sat (φ : Sentence) :
    fullStandardRoom.Sat fullStandardModel (compileSentence φ) ↔ natRoom.Sat natModel φ := by
  change (sentence φ).henkinEval (Silmaril.Logic.SecondOrderArithmetic.omegaStructure Set.univ)
    Silmaril.Logic.SecondOrderArithmetic.fullStandard.env₀ ↔ φ.eval Fin.elim0
  rw [Silmaril.Logic.SecondOrderArithmetic.Formula.henkin_omega]
  exact sentence_eval _ _

theorem compile_subst_numeral (p : Formula 1) (n : ℕ) :
    (formula 0 (Fin.cases (.var (height p)) Fin.elim0) p).substNum (height p)
        (term Fin.elim0 (Term.numeral (n := 0) n)) =
      some (compileSentence (Soundness.numeralInstance p n)).val := by
  have closedNumeral : ∀ k : ℕ, (term Fin.elim0 (Term.numeral (n := 0) k)).names = ∅ := by
    intro k
    exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      let ⟨i, _⟩ := term_names _ _ x hx
      Fin.elim0 i
  rw [formula_named_subst p 0 (height p) _ _ (Or.inr (Nat.zero_add _).le)
    (by simp [closedNumeral])]
  change some _ = some (formula 0 Fin.elim0 (p.inst (Term.numeral n)))
  rw [formula_inst]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  simp [Silmaril.Logic.SecondOrderArithmetic.Term.subst]

theorem compiled_provable_iff {φ : Sentence} :
    Nonempty (CompiledProof (compileSentence φ)) ↔ Soundness.Provable PAAxiom φ := by
  constructor
  · have reflect : ∀ {ψ : SOASentence}, CompiledProof ψ →
        ∀ χ, ψ = compileSentence χ → Soundness.Provable PAAxiom χ := by
      intro ψ d χ h
      cases d with
      | @ofPA ψ d =>
        have eq : ψ = χ := sentence_injective (congrArg Subtype.val h)
        exact ⟨eq ▸ d⟩
    exact fun ⟨d⟩ => reflect d φ rfl
  · exact fun ⟨d⟩ => ⟨.ofPA d⟩

end Silmaril.Proofs.Logic.Arithmetic.Institution
