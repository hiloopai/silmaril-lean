module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.MixedRadix

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

/-- Appending one variable groups the mixed-radix enumeration into contiguous blocks.
Within block `d`, index `k` decodes to the configuration for `k` in the prefix followed
by the appended variable's region `d`. The appended region is fixed while the prefix
configuration varies through the block. -/
theorem decode_append_digit (vs : Vars) (xi : String × VarInfo) (k d : Nat)
    (hk : k < combinations vs) (hd : d < (regions xi.2).length) :
    decode (vs ++ [xi]) (k + combinations vs * d) =
      decode vs k ++ [(xi.1, (regions xi.2)[d]!)] :=
  Proofs.Wasm.Wax.Full.Conditions.MixedRadix.decode_append_digit vs xi k d hk hd

/-- The first object of an appended-variable block is the prefix's first object with
that variable fixed to the block's region. -/
theorem decode_append_block_first (vs : Vars) (xi : String × VarInfo) (d : Nat)
    (hd : d < (regions xi.2).length) :
    decode (vs ++ [xi]) (combinations vs * d) =
      decode vs 0 ++ [(xi.1, (regions xi.2)[d]!)] := by
  simpa using decode_append_digit vs xi 0 d
    (by exact Proofs.Wasm.Wax.Full.Conditions.MixedRadix.combinations_pos vs) hd

/-- The indices represented by one appended-variable block form one contiguous
interval of the mixed-radix enumeration. -/
theorem append_block_index_interval (vs : Vars) (d k : Nat)
    (hk : k < combinations vs) :
    combinations vs * d ≤ k + combinations vs * d ∧
      k + combinations vs * d < combinations vs * (d + 1) := by
  rw [Nat.mul_succ]
  omega

/-- Every valid combined index has a prefix index and appended-variable block
index in range. -/
theorem append_index_decompose (vs : Vars) (xi : String × VarInfo) (n : Nat)
    (hn : n < combinations (vs ++ [xi])) :
    ∃ k d, k < combinations vs ∧ d < (regions xi.2).length ∧
      n = k + combinations vs * d :=
  Proofs.Wasm.Wax.Full.Conditions.MixedRadix.append_index_decompose vs xi n hn

/-- An index belongs to an appended-variable block exactly when it lies in that
block's contiguous interval. -/
theorem append_block_index_interval_iff (vs : Vars) (d n : Nat) :
    (∃ k, k < combinations vs ∧ n = k + combinations vs * d) ↔
      combinations vs * d ≤ n ∧ n < combinations vs * (d + 1) :=
  Proofs.Wasm.Wax.Full.Conditions.MixedRadix.append_block_index_interval_iff vs d n

end Silmaril.Wasm.Wax.Full.Conditions
