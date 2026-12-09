module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Staged.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

/-! Both directions between models of the staged script and the bounded
`ConcreteRC11.run` checker, for any supplied Preexec, metadata, valuation and
successful compilation. The metadata partition check is the only extra premise. -/

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.Staged

open Preexec PreexecCat Silmaril.Logic.Smt

variable {σ : Type} {p : Preexecution σ}

/-- Restriction: any model of the staged script decodes, from its own selector
and clock cells, to choices with a consistent checked report. UB is not excluded. -/
theorem checked_of_holds (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    (c : Compiled m v) {ρ : Model} (h : (script c).Holds ρ) :
    ∃ hr : @WitnessSmt.InRange (ids p).length ρ, WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
      ∃ r, ConcreteRC11.run p v (m.candidate (WitnessSmt.decode ρ hr)) display = .ok (.checked r) ∧
        r.consistent = true :=
  (WitnessSmt.Staged.decode c h).elim fun hr h => ⟨hr, h.1, (passes_iff m v hp _ display).mp h.2⟩

/-- Extension: choices with a consistent checked report extend to a model of
the staged definitions that leaves their encoded selectors and clocks unchanged. -/
theorem extend_of_checked (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    (c : Compiled m v) (w : WitnessSmt.Choices (ids p).length)
    (h : ∃ r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧ r.consistent = true) :
    ∃ τ, (script c).Holds τ ∧
      FiniteGuarded.Staged.Agrees (WitnessSmt.declarations (ids p).length) (WitnessSmt.encode w) τ :=
  WitnessSmt.Staged.extend c w ((passes_iff m v hp w display).mpr h)

/-- The staged counterpart of `PreexecSmt.script_sat_iff`. -/
theorem sat_iff (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    (c : Compiled m v) :
    (script c).Sat ↔ ∃ w r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧
      r.consistent = true :=
  (WitnessSmt.Staged.script_sat_iff c).trans (exists_congr fun w => passes_iff m v hp w display)

/-- The staged and expanded encodings are equisatisfiable, without the partition check. -/
theorem sat_iff_expanded (m : Metadata p) (v : σ) (c : Compiled m v) :
    (script c).Sat ↔ (m.script v).Sat :=
  (WitnessSmt.Staged.script_sat_iff c).trans (WitnessSmt.script_sat_iff (m.fixed v)).symm

end Silmaril.Cerberus.Bmc.PreexecSmt.Staged
