module

public import Silmaril.Logic.Halting.ZFC.Defs

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC

open Silmaril.Logic.Halting.ZFC
open Silmaril.Logic.SetTheory.Inductive
open Silmaril.Logic.Halting

private theorem run_iff (coding : ProofCoding) (fuel : Nat) :
    run coding fuel = true ↔ ∃ code < fuel, coding.check code = true := by
  induction fuel with
  | zero => simp [run]
  | succ fuel ih =>
    rw [run, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨code, hlt, checked⟩ | checked)
      · exact ⟨code, Nat.lt_succ_of_lt hlt, checked⟩
      · exact ⟨fuel, Nat.lt_succ_self fuel, checked⟩
    · rintro ⟨code, hlt, checked⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with before | last
      · exact Or.inl ⟨code, before, checked⟩
      · exact Or.inr (last ▸ checked)

theorem halts_iff_checked (coding : ProofCoding) :
    (computation coding).Halts () ↔ ∃ code, coding.check code = true := by
  constructor
  · rintro ⟨fuel, success⟩
    obtain ⟨code, _, checked⟩ := (run_iff coding fuel).mp success
    exact ⟨code, checked⟩
  · rintro ⟨code, checked⟩
    exact ⟨code + 1, (run_iff coding (code + 1)).mpr ⟨code, Nat.lt_succ_self _, checked⟩⟩

theorem halts_iff_inconsistent (coding : ProofCoding) : (computation coding).Halts () ↔ Provable .bot := by
  rw [halts_iff_checked]
  constructor
  · rintro ⟨code, checked⟩
    cases decoded : coding.decode .bot code with
    | none => simp [ProofCoding.check, decoded] at checked
    | some proof => exact ⟨proof⟩
  · rintro ⟨proof⟩
    obtain ⟨code, decoded⟩ := coding.complete .bot proof
    exact ⟨code, by simp [ProofCoding.check, decoded]⟩

private theorem instantiate_shifted (p : Formula 1) :
    (p.subst (Formula.lift (Fin.succ : Fin 0 → Fin 1))).instantiate 0 = p := by
  rw [Formula.instantiate, Formula.subst_subst]
  have h : Fin.cases (0 : Fin 1) id ∘ Formula.lift (Fin.succ : Fin 0 → Fin 1) = id := by
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  rw [h, Formula.subst_id]

private def existsMap {p q : Formula 1}
    (mapProof : ∀ {Γ}, ZFC.Derivation Γ p → ZFC.Derivation Γ q)
    {Γ : List (Formula 0)} (d : ZFC.Derivation Γ (.ex p)) : ZFC.Derivation Γ (.ex q) := by
  apply Classical.Derivation.exE d
  change ZFC.Derivation _ (.ex (q.subst (Formula.lift Fin.succ)))
  apply Classical.Derivation.exI (0 : Fin 1)
  rw [instantiate_shifted]
  exact mapProof (.hyp (List.mem_cons_self ..))

/-- The code-level verification rules give both directions by existential elimination and
introduction in the object-language calculus. -/
def internalEquivalence (A : Arithmetization) :
    ZFC.Derivation [] (.iff A.haltingSentence (A.provabilitySentence .bot)) :=
  .iffI (.impI (existsMap (fun h => A.checkSound (.conjR h)) (.hyp (List.mem_cons_self ..))))
    (.impI (existsMap (fun h => .conjI (A.scheduleComplete h) (A.checkComplete h))
      (.hyp (List.mem_cons_self ..))))

def nonhaltingImpliesConsistency (A : Arithmetization) :
    ZFC.Derivation [] (.imp A.nonhaltingSentence A.consistencySentence) := by
  apply Classical.Derivation.impI
  apply Classical.Derivation.impI
  apply Classical.Derivation.impE (Classical.Derivation.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact existsMap (fun h => .conjI (A.scheduleComplete h) (A.checkComplete h))
    (.hyp (List.mem_cons_self ..))

theorem standard_halting_iff (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) :
    A.haltingSentence.holds (M := ZFSet.{0}) ↔ (computation coding).Halts () := by
  rw [halts_iff_checked]
  change (∃ x : ZFSet.{0}, A.scheduled.eval _ ∧ A.checked.eval (Fin.cons x Fin.elim0)) ↔ _
  constructor
  · rintro ⟨x, _, checked⟩
    obtain ⟨n, _, hn⟩ := (standard.checked x).mp checked
    exact ⟨n, hn⟩
  · rintro ⟨n, checked⟩
    exact ⟨Silmaril.Logic.SetTheory.numeral n, standard.scheduled n, (standard.checked _).mpr ⟨n, rfl, checked⟩⟩

theorem standard_represents (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) (φ : Silmaril.Logic.Halting.Sentence Unit) :
    (A.translate φ).holds (M := ZFSet.{0}) ↔ φ.Sat (computation coding) := by
  cases φ with
  | halts p => cases p; exact standard_halting_iff coding A standard
  | nonhalts p => cases p; exact not_congr (standard_halting_iff coding A standard)

theorem standard_provability_iff (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) (φ : Formula 0) :
    (A.provabilitySentence φ).holds (M := ZFSet.{0}) ↔ Provable φ := by
  change (∃ x : ZFSet.{0}, (A.proofCode φ).eval (Fin.cons x Fin.elim0)) ↔ _
  constructor
  · rintro ⟨x, valid⟩
    obtain ⟨code, _, checked⟩ := (standard.proofCode φ x).mp valid
    cases decoded : coding.decode φ code with
    | none => simp [decoded] at checked
    | some proof => exact ⟨proof⟩
  · rintro ⟨proof⟩
    obtain ⟨code, decoded⟩ := coding.complete φ proof
    exact ⟨Silmaril.Logic.SetTheory.numeral code, (standard.proofCode φ _).mpr
      ⟨code, rfl, by simp [decoded]⟩⟩

def proofOfAcceptedCode {coding : ProofCoding} {A : Arithmetization}
    (certificates : NumericalCertificates coding A) (code : Nat) (accepted : coding.check code = true) :
    ZFC.Derivation [] A.haltingSentence :=
  existsMap (fun h => .conjI (certificates.schedule code h) (certificates.accept code accepted h))
    (certificates.existsNumeral code)

end Silmaril.Proofs.Logic.Halting.ZFC
