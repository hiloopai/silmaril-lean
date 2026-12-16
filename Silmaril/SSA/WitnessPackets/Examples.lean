module

public import Silmaril.SSA.WitnessPackets.Example.Defs
import Silmaril.Proofs.SSA.WitnessPackets.Example

/-! # Hiding opposite tags when there is no common dispatcher -/

public section

namespace SSA.WitnessPackets.Example

open Ref SSA.Std RecordSaturation RecordBasis.Example HeapTypicality BaseRuleRepair

local notation "C" => RecordBasis.Example.cell

/-- The hidden entry is exactly the union in `RecordBasis.Example.no_selector`. -/
theorem hidden_tagged : hidden tagged = (C 0).or (C 1) := Proofs.hidden_tagged

/-- No admitted witness exposes the original argument. -/
theorem invisible : visible tagged = .bot := Proofs.invisible

/-- Even the original heap does not determine the argument. -/
theorem not_recoverable : ¬ BaseRecordEquality.Recoverable (.arr Loc (hidden tagged) .none) :=
  Proofs.not_recoverable

/-- Each side can expose any one fresh packet address. -/
theorem spare : SpareNames tagged := Proofs.spare

/-- No restriction on exits, endpoints, grade or witness-dependent cuts. -/
theorem hide {l : sig.LTy} {L : LTyR (model ℕ) [] l} {φ : Fx}
    {t u : RTm (model ℕ) [] l (.lab (.arr Loc))}
    (d : TypedEquation (specs ℕ) (effects ℕ) L.wk t.wk u.wk (.arr Loc tagged φ)) :
    TypedEquation (specs ℕ) (effects ℕ) L t u (.arr Loc ((C 0).or (C 1)) φ) :=
  hidden_tagged ▸ ex_of_spare spare d

end SSA.WitnessPackets.Example
