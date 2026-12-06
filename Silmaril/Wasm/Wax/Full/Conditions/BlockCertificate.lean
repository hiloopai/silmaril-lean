module

public import Silmaril.Wasm.Wax.Full.Conditions.MixedRadix
public import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.BlockCertificate

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

abbrev blockIndices := Proofs.Wasm.Wax.Full.Conditions.BlockCertificate.blockIndices
abbrev FixedOutcomeBlockCertificate :=
  Proofs.Wasm.Wax.Full.Conditions.BlockCertificate.FixedOutcomeBlockCertificate

theorem fixed_outcomes_append_block
    (vs : Vars) (xi : String × VarInfo) (conds : List Cond) (d : Nat)
    {seed : Config} {v : List Bool}
    (hcert : FixedOutcomeBlockCertificate vs xi conds d seed v) :
    ∀ k ∈ List.range (combinations vs),
      outcomes (vs ++ [xi]) conds (decode (vs ++ [xi]) (k + combinations vs * d)) = v :=
  Proofs.Wasm.Wax.Full.Conditions.BlockCertificate.fixed_outcomes_append_block
    vs xi conds d hcert

theorem blocksConstant_of_fixed_outcomes
    (vs : Vars) (xi : String × VarInfo) (conds : List Cond) (d : Nat)
    {seed : Config} {v : List Bool}
    (hcert : FixedOutcomeBlockCertificate vs xi conds d seed v) :
    BlocksConstant (fun n => outcomes (vs ++ [xi]) conds (decode (vs ++ [xi]) n))
      [blockIndices vs d] :=
  Proofs.Wasm.Wax.Full.Conditions.BlockCertificate.blocksConstant_of_fixed_outcomes
    vs xi conds d hcert

theorem greedy_block_of_fixed_outcomes
    (vs : Vars) (xi : String × VarInfo) (conds : List Cond) (d : Nat)
    (seen : List (List Bool)) {seed : Config} {v : List Bool}
    (hcert : FixedOutcomeBlockCertificate vs xi conds d seed v) :
    greedyFrom (fun n => outcomes (vs ++ [xi]) conds (decode (vs ++ [xi]) n))
        seen (blockIndices vs d) =
    greedyFrom (fun n => outcomes (vs ++ [xi]) conds (decode (vs ++ [xi]) n))
        seen [combinations vs * d] :=
  Proofs.Wasm.Wax.Full.Conditions.BlockCertificate.greedy_block_of_fixed_outcomes
    vs xi conds d seen hcert

theorem blockIndices_valid
    (vs : Vars) (xi : String × VarInfo) (d : Nat)
    (hd : d < (regions xi.2).length) :
    ∀ n ∈ blockIndices vs d, n < combinations (vs ++ [xi]) :=
  Proofs.Wasm.Wax.Full.Conditions.BlockCertificate.blockIndices_valid vs xi d hd

end Silmaril.Wasm.Wax.Full.Conditions
