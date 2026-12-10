module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Realization.Defs
public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Thms
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Realization.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic

open Core Core.Dynamics Initialized.Operational Silmaril.Logic.Smt

/-- Realize the model at the erased expression in any caller. The live
pointer and concrete four-byte slot are independent operational premises
on true. Neither is needed to execute the inactive branch. -/
theorem agreement (p : Profile Unit) (b : Bool) {ρ : Model} (hs : (query p b).Holds ρ)
    (f : Program) (ls : Labels) (env : Env) (m : Mem.Concrete.State) (k : List Frame)
    (hf : env.lookup p.flag = some (boolean b))
    (read : b = true → env.lookup p.ptr =
      some (.object (.pointer (.allocated p.input.allocation p.input.base.index))) ∧ Slot p m) :
    Agreement p b ρ f ls env m k :=
  Proofs.agreement p b hs f ls env m k hf read

open Installed

/-- For every interpretation of the emitted script satisfying its declarations
and assertions, the installed program realizes its active projection from
initialization through labelled halt. The program supplies the slot and bit. -/
theorem realize (v : Signed) (b : Bool) {q : Script} {ρ : Model}
    (gen : compile (profile v) b = some q) (hs : q.Holds ρ) :
    ∃ s ls env m, Realization v b ρ s ls env m :=
  Proofs.realize v b gen hs

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic
