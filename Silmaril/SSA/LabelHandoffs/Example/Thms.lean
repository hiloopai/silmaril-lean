module

public import Silmaril.SSA.LabelHandoffs.Example.Defs
public import Silmaril.SSA.WitnessPackets.Names.Thms
import Silmaril.Proofs.SSA.LabelHandoffs.Example
import Silmaril.Proofs.SSA.LabelHandoffs.Depends

/-! # Two proofs on an empty-context one-cell domain -/

public section
namespace SSA.LabelHandoffs.Example
open Ref SSA.Std BasePreservation.Escape RecordDerivations
open RecordBasis.Example (Loc)
variable {Γ : Ctx sig}

/-- The updated heap contains the old part. The next handler receives
the name of the argument, even if it names neither cell. -/
theorem send_type (P : Assn I (Loc :: Γ)) :
    Proven (.reg .part (Names.arg.inputs (domain (P.star .top)).wk) (send Γ) P Fx.none) :=
  Proofs.send_type P

/-- Change the observation from U to P, inline the handler and remove
the observation. The middle handler depends on P. -/
theorem compare (P : Assn I (Loc :: Γ)) {U : Assn I (Loc :: Γ)} (h : P.Entails U) :
    Flow false (.eqLab exits (checked U) (bare Γ) (domain P)) :=
  Proofs.compare P h

theorem meet_test : Proven (.eqLab exits (checked either) (bare []) (domain either)) :=
  Proofs.meet_test

theorem cut : Flow false (.eqLab exits.wk (checked either).wk (bare []).wk (domain selected)) :=
  Proofs.cut

theorem uses_witness : ¬ Omits (checked selected) :=
  Proofs.uses_witness

theorem domain_eq : (domain selected).ex = domain either :=
  congrArg domain Proofs.hidden_eq

/-- No available determinate packet, of any key sort, covers the location witness. -/
theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [] Loc Z) : ¬ q.Covers selected :=
  Proofs.no_packet q

/-- Hiding the key in a single chain gives the same conclusion as the
two separate proofs on the entries for 0 and 1. -/
theorem ex_test : Proven (.eqLab exits (checked either) (bare []) (domain either)) :=
  domain_eq ▸ LabelHandoffs.ex cut

end SSA.LabelHandoffs.Example
