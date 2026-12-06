module

public import Silmaril.Wasm.Wax.Full.Conditions.BlockCertificate
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.TraversalInvariant

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

/-- A duplicate-free production digit node extends to every decoded descendant
in its mixed-radix prefix block. -/
theorem config_extends_production_digit
    (vs : Vars) (xi : String × VarInfo) (k d : Nat)
    (hk : k < combinations vs) (hd : d < (regions xi.2).length)
    (huniq : hasDuplicateNames (vs ++ [xi]) = false) :
    Config.Extends [(xi.1, (regions xi.2)[d]!)]
      (decode (vs ++ [xi]) (k + combinations vs * d)) :=
  Proofs.Wasm.Wax.Full.Conditions.TraversalInvariant.config_extends_production_digit_of_unique
    vs xi k d hk hd huniq

/-- The production one-digit node closes a fixed-outcome block certificate when
its actual partial evaluator result is known. -/
theorem fixedOutcomeBlockCertificate_of_production_digit
    (vs : Vars) (xi : String × VarInfo) (conds : List Cond) (d : Nat)
    (v : List Bool) (huniq : hasDuplicateNames (vs ++ [xi]) = false)
    (hd : d < (regions xi.2).length)
    (hfixed : fixedOutcomes conds [(xi.1, (regions xi.2)[d]!)] = some v) :
    FixedOutcomeBlockCertificate vs xi conds d
      [(xi.1, (regions xi.2)[d]!)] v :=
  Proofs.Wasm.Wax.Full.Conditions.TraversalInvariant.fixedOutcomeBlockCertificate_of_production_digit
    vs xi conds d v huniq hd hfixed

end Silmaril.Wasm.Wax.Full.Conditions
