module

public import Silmaril.Wasm.Wax.Full.Conditions.Bounded
public import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees
public import Silmaril.Wasm.Wax.Full.Conditions.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.MixedRadix
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.MixedRadix

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.BlockCertificate

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

def blockIndices (vs : Vars) (d : Nat) : List Nat :=
  combinations vs * d :: (List.range (combinations vs)).tail.map
    (fun k => k + combinations vs * d)

def FixedOutcomeBlockCertificate (vs : Vars) (xi : String × VarInfo)
    (conds : List Cond) (d : Nat) (seed : Config) (v : List Bool) : Prop :=
  fixedOutcomes conds seed = some v ∧
    ∀ k ∈ List.range (combinations vs),
      seed.Extends (decode (vs ++ [xi]) (k + combinations vs * d))

theorem fixed_outcomes_append_block
    (vs : Vars) (xi : String × VarInfo) (conds : List Cond) (d : Nat)
    {seed : Config} {v : List Bool}
    (hcert : FixedOutcomeBlockCertificate vs xi conds d seed v) :
    ∀ k ∈ List.range (combinations vs),
      outcomes vs conds (decode (vs ++ [xi]) (k + combinations vs * d)) = v := by
  intro k hk
  exact fixedOutcomes_sound vs (hcert.2 k hk) conds v hcert.1

theorem blocksConstant_of_fixed_outcomes
    (vs : Vars) (xi : String × VarInfo) (conds : List Cond) (d : Nat)
    {seed : Config} {v : List Bool}
    (hcert : FixedOutcomeBlockCertificate vs xi conds d seed v)
    (_hd : d < (regions xi.2).length) :
    BlocksConstant
      (fun n => outcomes vs conds (decode (vs ++ [xi]) n))
      [blockIndices vs d] := by
  intro block hb
  simp only [List.mem_singleton] at hb
  subst block
  refine ⟨combinations vs * d, (blockIndices vs d).tail, rfl, ?_⟩
  · intro n hn
    change n ∈ (List.range (combinations vs)).tail.map
      (fun k => k + combinations vs * d) at hn
    obtain ⟨k, hk, heq⟩ := List.mem_map.mp hn
    subst n
    have hk' : k ∈ (List.range (combinations vs)).tail := hk
    have hk'' : k < combinations vs := by
      exact List.mem_range.mp (List.mem_of_mem_tail hk')
    have hconst := fixed_outcomes_append_block vs xi conds d hcert k
      (by exact List.mem_range.mpr hk'')
    have hhead := fixed_outcomes_append_block vs xi conds d hcert 0
      (by simp [Silmaril.Proofs.Wasm.Wax.Full.Conditions.MixedRadix.combinations_pos vs])
    have hhead' : outcomes vs conds (decode (vs ++ [xi])
        (combinations vs * d)) = v := by simpa using hhead
    exact hconst.trans hhead'.symm

theorem greedy_block_of_fixed_outcomes
    (vs : Vars) (xi : String × VarInfo) (conds : List Cond) (d : Nat)
    (seen : List (List Bool)) {seed : Config} {v : List Bool}
    (hcert : FixedOutcomeBlockCertificate vs xi conds d seed v)
    (hd : d < (regions xi.2).length) :
    greedyFrom (fun n => outcomes vs conds (decode (vs ++ [xi]) n))
        seen (blockIndices vs d) =
      greedyFrom (fun n => outcomes vs conds (decode (vs ++ [xi]) n))
        seen [combinations vs * d] := by
  have hblocks := greedyFrom_flatten_blocks
    (fun n => outcomes vs conds (decode (vs ++ [xi]) n)) seen [blockIndices vs d]
    (blocksConstant_of_fixed_outcomes vs xi conds d hcert hd)
  simpa [blockHeads, blockIndices] using hblocks

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.BlockCertificate
