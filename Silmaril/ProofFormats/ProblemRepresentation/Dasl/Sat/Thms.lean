module

public import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat.Defs
public import Silmaril.ProofFormats.DaslSyntax.Thms
public import Silmaril.ProofFormats.ProblemRepresentation.Thms
import Silmaril.Proofs.ProofFormats.ProblemRepresentation.Dasl.Sat

public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat

open Silmaril.Formats.Dasl (Value)
open Silmaril.Logic.SAT (CNF Lit)
open Silmaril.Logic.SAT.LRAT (Step)
open Silmaril.Logic.Smt (SE)

theorem readLit_eq_some {form : SE} {lit : Lit} :
    readLit? form = some lit ↔ lit ≠ 0 ∧ .atom lit.repr = form :=
  Proofs.ProofFormats.ProblemRepresentation.Dasl.Sat.readLit_eq_some

/-- Successful structural decoding gives precisely the canonical form and
preserves all clause and literal occurrences in order. -/
theorem readForm_eq_some {form : SE} {formula : CNF} :
    readForm? form = some formula ↔ ZeroFree formula ∧ formulaForm formula = form :=
  Proofs.ProofFormats.ProblemRepresentation.Dasl.Sat.readForm_eq_some

/-- A successful value recovers exactly the canonical S-expression after
expanded object wrappers have been opened. -/
theorem read_eq_some {value : Value} {formula : CNF} :
    read? value = some formula ↔ DaslSyntax.read value = some (formulaForm formula) ∧ ZeroFree formula := by
  simp only [read?, Option.bind_eq_some_iff, readForm_eq_some]
  exact ⟨fun ⟨_, h, valid, e⟩ => ⟨e.symm ▸ h, valid⟩, fun ⟨h, valid⟩ => ⟨_, h, valid, rfl⟩⟩

theorem read_write_iff (policy : DaslSyntax.Placement) (formula : CNF) :
    read? (write policy formula) = some formula ↔ ZeroFree formula := by
  simp [read_eq_some, write, DaslSyntax.read_render]

theorem read_write (policy : DaslSyntax.Placement) {formula : CNF} (valid : ZeroFree formula) :
    read? (write policy formula) = some formula :=
  (read_write_iff policy formula).mpr valid

theorem dimacs_zeroFree {text : String} {formula : CNF}
    (h : Dimacs.parse? text = some formula) : ZeroFree formula :=
  Proofs.ProofFormats.ProblemRepresentation.Dasl.Sat.dimacs_zeroFree h

theorem dimacs_per_iff (a b : String) :
    per.rel (.inr a) (.inr b) ↔ Dimacs.per.rel a b := Iff.rfl

/-- A successfully read DIMACS text and any rendering of its exact ordered
formula share one class. -/
theorem write_dimacs_equiv (policy : DaslSyntax.Placement) {text : String} {formula : CNF}
    (h : Dimacs.parse? text = some formula) : per.rel (.inl (write policy formula)) (.inr text) :=
  ⟨formula, read_write policy (dimacs_zeroFree h), h⟩

theorem model_equiv {a b : Value ⊕ String} (h : per.rel a b) :
    ((modelPER Dimacs.holds).decodePull decode?).rel a b :=
  decoder_sub_modelPER Dimacs.holds decode? h

/-- Exact ordered equality permits replay of the same LRAT steps, including
clause identifiers. -/
theorem checkLrat_eq {a b : Value ⊕ String} (h : per.rel a b) (trace : List Step) :
    checkLrat a trace = checkLrat b trace := by
  obtain ⟨_, ha, hb⟩ := h
  simp [checkLrat, ha, hb]

end Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat
