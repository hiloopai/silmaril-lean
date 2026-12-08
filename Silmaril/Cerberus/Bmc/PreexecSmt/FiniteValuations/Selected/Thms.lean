module

public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Defs
public import Silmaril.Logic.Smt.FiniteGuarded.Staged.Defs
import Silmaril.Proofs.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected

/-! Exact model selection of the Boolean valuation. `FiniteValuations.script` is
unchanged; this is a separate script over the same selector/clock declarations
plus one Boolean tag cell per key. -/

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected

open Preexec Silmaril.Logic.Smt
open FiniteGuarded.Staged (Agrees Sorted)

/-- Tag names are fresh for every witness selector/clock name. -/
theorem tagName_ne_name (j i : Nat) : tagName j ≠ WitnessSmt.name i := Proofs.tagName_ne_name j i

/-- All declared names are distinct, so each name has exactly one typed binding:
`int` for selectors/clocks and `bool` for tags. -/
theorem declarations_nodup (n k : Nat) : ((declarations n k).map Prod.fst).Nodup :=
  Proofs.declarations_nodup n k

/-- Exact same-model selection: a model satisfies the tagged script iff its tag
cells are Boolean and it satisfies the unchanged fixed script at the valuation
those cells record. -/
theorem holds_iff {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) (ρ : Model) :
    (script m).Holds ρ ↔ Sorted (tagDecls k) ρ ∧ (m.script (decodeTags k ρ)).Holds ρ :=
  Proofs.holds_iff m ρ

/-- Extension: a model of the fixed script at `v` becomes a model of the tagged
script recording `v`, unchanged on every selector/clock declaration. -/
theorem extend {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) {ρ : Model} {v : Fin k → Bool}
    (h : (m.script v).Holds ρ) :
    (script m).Holds (encodeTags ρ v) ∧ decodeTags k (encodeTags ρ v) = v ∧
      Agrees (WitnessSmt.declarations (ids p).length) ρ (encodeTags ρ v) :=
  Proofs.extend m h

/-- Restriction: the same model, with all selector/clock cells unchanged, satisfies
the existing untagged union script over the full Boolean domain. -/
theorem restrict {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) {ρ : Model}
    (h : (script m).Holds ρ) : (FiniteValuations.script m (Logic.boolDomain k)).Holds ρ :=
  Proofs.restrict m h

/-- Tagging preserves satisfiability of the existing exhaustive union. -/
theorem sat_iff {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) :
    (script m).Sat ↔ (FiniteValuations.script m (Logic.boolDomain k)).Sat :=
  Proofs.sat_iff m

open GenericExtraction.ModelUB in
/-- At the valuation decoded from the model's tag cells: the decoded witness has a
consistent checked report, and the extracted UB view is the masked race projection
of the readout. The race readout still evaluates that valuation's compiled `race`
terms in the model; it is not a declared output. UB is not a rejection. -/
theorem extract_of_holds {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p)
    (hp : m.checkPartition = true) (display : Bool) {ρ : Model} (h : (script m).Holds ρ) :
    let v := decodeTags k ρ
    (m.script v).Holds ρ ∧ ∃ hr : @WitnessSmt.InRange (ids p).length ρ,
      WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
      Agrees (DecodedUB.readout (m.fixed v) ρ) ((m.candidate (WitnessSmt.decode ρ hr)).envForRC11 p v display) ∧
      (∃ r, ConcreteRC11.run p v (m.candidate (WitnessSmt.decode ρ hr)) display = .ok (.checked r) ∧
        r.consistent = true) ∧
      let c := m.candidate (WitnessSmt.decode ρ hr)
      let es := edges p c display (DecodedUB.readout (m.fixed v) ρ)
      ubView (GenericExtraction.extract p v c display) = some ([("race", es)], es.isEmpty) :=
  Proofs.extract_of_holds m hp display h

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected
