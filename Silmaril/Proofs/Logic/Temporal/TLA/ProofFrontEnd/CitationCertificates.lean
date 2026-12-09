module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates.Defs
import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Thms

namespace Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates

open Silmaril.Logic.Temporal.TLA.ProofFrontEnd
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates
open Silmaril.Logic.Temporal.TLA.DataElab
open Silmaril.Logic.Temporal.TLA Resolution

universe u

variable {V : Type u}

/-- A formula accepted by `renames` holds exactly where the library formula
holds at the renamed valuation. -/
public theorem holds_of_renames {rename : BindingId → Option BindingId} {library host : Formula}
    (renamed : renames rename library host = true) (model : Interpretation V)
    (valuation : Valuation V) :
    Formula.holds model valuation host ↔
      Formula.holds model (renamedValuation rename valuation) library := by
  unfold Formula.holds
  rw [eval_of_renames _ _ _ _ _ _ renamed]
  exact Iff.rfl

/-- Formulas that `renames some` relates hold together. -/
public theorem holds_of_same {left right : Formula} (same : renames some left right = true)
    (model : Interpretation V) (valuation : Valuation V) :
    Formula.holds model valuation right ↔ Formula.holds model valuation left := by
  rw [holds_of_renames same]
  cases valuation
  rfl

private theorem booleanAtom_isBoolean {formula : Formula} (atom : booleanAtom formula = true)
    (model : Interpretation V) (valuation : Valuation V) (witnesses : Nat → V) target :
    model.booleans.IsBoolean (formula.eval model.operations model.booleans
      noExternal valuation witnesses target) := by
  match formula, atom with
  | .eq .., _ | .mem .., _ =>
    simp only [Term.eval]
    exact model.booleans.isBoolean_ofProp _
  | .boolean b, _ =>
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- A derivation accepted by `check` proves its goal from its context in every
interpretation. -/
public theorem Derivation.sound (model : Interpretation V) :
    ∀ (derivation : Derivation) (context : List Formula) (goal : Formula),
      derivation.check context goal = true → ∀ valuation : Valuation V,
        (∀ formula ∈ context, Formula.holds model valuation formula) →
        Formula.holds model valuation goal
  | .premise index, context, goal, checked, valuation, holds => by
    unfold Derivation.check at checked
    split at checked
    · rename_i formula found
      exact (holds_of_same checked model valuation).mpr
        (holds formula (List.mem_of_getElem? found))
    · exact absurd checked Bool.false_ne_true
  | .have fact justification rest, context, goal, checked, valuation, holds => by
    unfold Derivation.check at checked
    split at checked
    · rename_i left right
      simp only [Bool.and_eq_true] at checked
      obtain ⟨⟨atom, justified⟩, rested⟩ := checked
      unfold Formula.holds
      simp only [Term.eval]
      rcases booleanAtom_isBoolean atom model valuation
        (fun _ => (Operations.base (fragment := .core) model.operations).enum [])
        valuation.flexible with isTrue | isFalse
      · -- The antecedent holds, so the fact does, and then the consequent.
        have factHolds := Derivation.sound model justification _ fact justified valuation
          fun formula member => by
            rcases List.mem_append.mp member with member | member
            · exact holds formula member
            · rw [List.mem_singleton] at member
              subst member
              exact isTrue
        have rightHolds := Derivation.sound model rest _ right rested valuation
          fun formula member => by
            rcases List.mem_append.mp member with member | member
            · exact holds formula member
            · rw [List.mem_singleton] at member
              subst member
              exact factHolds
        unfold Formula.holds at rightHolds
        rw [rightHolds]
        simp [Logic.eval]
      · -- A false antecedent makes the implication true.
        rw [isFalse]
        simp [Logic.eval]
    · exact absurd checked Bool.false_ne_true
  | .cut formula justification formulaProof, context, goal, checked, valuation, holds => by
    unfold Derivation.check at checked
    simp only [Bool.and_eq_true] at checked
    have formulaHolds := Derivation.sound model formulaProof context formula checked.2 valuation holds
    exact Derivation.sound model justification _ goal checked.1 valuation fun other member => by
      rcases List.mem_append.mp member with member | member
      · exact holds other member
      · rw [List.mem_singleton] at member
        subst member
        exact formulaHolds

private theorem holds_of_renamesList {rename : BindingId → Option BindingId} (model : Interpretation V)
    (valuation : Valuation V) :
    ∀ (libraries hosts : List Formula), renamesList rename libraries hosts = true →
      (∀ host ∈ hosts, Formula.holds model valuation host) →
      ∀ library ∈ libraries, Formula.holds model (renamedValuation rename valuation) library
  | [], [], _, _ => by simp
  | library :: libraries, host :: hosts, renamed, holds => by
    simp only [renamesList, Bool.and_eq_true] at renamed
    intro formula member
    rcases List.mem_cons.mp member with rfl | member
    · exact (holds_of_renames renamed.1 model valuation).mp (holds host (List.mem_cons_self ..))
    · exact holds_of_renamesList model valuation libraries hosts renamed.2
        (fun other found => holds other (List.mem_cons_of_mem _ found)) formula member
  | [], _ :: _, renamed, _ | _ :: _, [], renamed, _ => by simp [renamesList] at renamed

/-- A passing import check gives the substituted judgment: the host premises
are the library premises at the renamed valuation, the derivation gives the
library goal there, and that is the host goal. -/
public theorem ImportCertificate.valid {certificate : ImportCertificate}
    (checked : certificate.check = true) (model : Interpretation V) : certificate.Valid model := by
  intro valuation holds
  simp only [ImportCertificate.check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨derived, _⟩, premises⟩, goal⟩, _⟩ := checked
  exact (holds_of_renames goal model valuation).mpr
    (Derivation.sound model _ _ _ derived _
      (holds_of_renamesList model valuation _ _ premises holds))

/-- A passing leaf check gives the substituted goal wherever the cited facts hold. -/
public theorem LeafCertificate.goal_holds {certificate : LeafCertificate}
    (checked : certificate.check = true) (model : Interpretation V) (valuation : Valuation V)
    (facts : ∀ fact ∈ certificate.facts, Formula.holds model valuation fact) :
    Formula.holds model valuation certificate.imported.hostGoal := by
  simp only [LeafCertificate.check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨imported, discharged⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := checked
  refine ImportCertificate.valid imported model valuation fun premise member => ?_
  simp only [LeafCertificate.discharged, List.all_eq_true, List.any_eq_true] at discharged
  obtain ⟨fact, cited, same⟩ := discharged premise member
  exact (holds_of_same same model valuation).mpr (facts fact cited)

end Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.CitationCertificates
