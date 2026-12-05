module

public import Silmaril.Cerberus.Bmc.CoreCopySmt.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreCopySmt.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreCopySmt

open CoreVariadic Preexec PreexecCat
open Silmaril.Logic.Smt

theorem Inputs.literals_agree {n : Nat} (Γ : List (String × Ty)) (ρ : Model)
    (active : Fin n → Bool) (values : ScalarValues n) :
    (literals active values).Agrees Γ ρ active values :=
  Proofs.Cerberus.Bmc.CoreCopySmt.literals_agree Γ ρ active values

/-- Under a sort-correct decoding, the emitted term evaluates to a Boolean,
with exactly the copy check's truth value. -/
theorem eval_copy {n : Nat} {x : Inputs n} {Γ : List (String × Ty)} {ρ : Model}
    {active : Fin n → Bool} {values : ScalarValues n} (h : x.Agrees Γ ρ active values) (l r : Fin n) :
    (copyTerm x l r).eval Γ ρ = some (.bool (values.checkCopy active (l, r))) :=
  Proofs.Cerberus.Bmc.CoreCopySmt.eval_copy h l r

/-- Exact satisfaction of the whole raw-copy block under explicit agreement
with the supplied valuation and decoded scalar cells. -/
theorem assertions_holds_iff {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (v : σ) {x : Inputs (ids m.preexec).length}
    {Γ : List (String × Ty)} {ρ : Model} {values : ScalarValues (ids m.preexec).length}
    (h : x.Agrees Γ ρ (fun i => activeB m.preexec v (actionId m.preexec i)) values) :
    Holds Γ ρ (assertions table x) ↔
      values.Copies (fun i => activeB m.preexec v (actionId m.preexec i)) table.pairs :=
  Proofs.Cerberus.Bmc.CoreCopySmt.holds_copy_terms h table.pairs

end Silmaril.Cerberus.Bmc.CoreCopySmt
