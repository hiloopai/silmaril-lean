module

public import Silmaril.Calculi.SSABridge.Dataflow.Programs
import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Normalization

/-! # Congruence through the case, loop and sequential inclusion -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open SSABridge.Dataflow Isotope Morphism

variable {P E : Type} {Δ : SSA.Ctx (sig P E)}

theorem program_embed_case (x : Program P E (A :: Δ)) :
    CaseIter.embed x.caseCode = toIter x.source := by
  cases x with
  | expr a => exact a.embed_case
  | branch l r =>
    exact congrArg₂ (LetIter.LocallyNameless.Tm.case (.op (.imp .select) (.bv 0))) l.embed_case r.embed_case

theorem program_case_normal (x : Program P E (A :: Δ)) :
    LetCase.LocallyNameless.Equiv false .nil (context (A :: Δ)) x.caseCode x.normal.caseCode B := by
  cases x with
  | expr a => exact case_normal a
  | branch l r => exact .case (.refl (.op .bv)) (case_normal l) (case_normal r)

theorem program_source_normal (x : Program P E Δ) : SSA.Eqv x.source x.normal.source := by
  cases x with
  | expr a => exact source_normal a
  | branch l r => exact .case_congr (.refl _) (source_normal l) (source_normal r)
  | loop l r =>
    exact .iter_congr (.refl _) (.eop_congr (S := sig P E) .step
      (.case_congr (.refl _) (source_normal l) (source_normal r)))

theorem program_iter_normal (x : Program P E Δ) :
    LetIter.LocallyNameless.Equiv false .nil (context Δ) (toIter x.source) (toIter x.normal.source) B := by
  have arm (a : Plan P E) := CaseIter.embed_equiv (case_normal a)
  simp only [Plan.embed_case] at arm
  cases x with
  | expr a => exact arm a
  | branch l r => exact .case (.refl (.op .bv)) (arm l) (arm r)
  | loop l r => exact .iter (.refl (.op .unit)) (.op (.case (.refl (.op .bv)) (arm l) (arm r)))

theorem program_par_normal (x : Program P E Δ) (h : x.admitted) :
    LetParIter.Equiv false .nil x.typing x.normal.typing := by
  cases x with
  | expr a => exact par_normal a h
  | branch l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact .case (.refl _) (par_normal l hl) (par_normal r hr)
  | loop l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact .iter (.refl _) (.op (.case (.refl _) (par_normal l hl) (par_normal r hr)))

theorem program_par_serial (x : Program P E Δ) (h : x.admitted) :
    LetParIter.Equiv false .nil x.typing (parDerivation x.source) := by
  cases x with
  | expr a => exact par_serial a h
  | branch l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact .case (.refl _) (par_serial l hl) (par_serial r hr)
  | loop l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact .iter (.refl _) (.op (.case (.refl _) (par_serial l hl) (par_serial r hr)))

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
