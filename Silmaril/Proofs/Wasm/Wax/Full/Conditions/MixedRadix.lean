module
public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete

@[expose] public section
namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.MixedRadix
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete

theorem combinations_pos (vs : Vars) : 0 < combinations vs := by
  induction vs with
  | nil => simp [combinations]
  | cons xi vs ih =>
    rw [combinations_cons]
    have hr : 0 < (regions xi.2).length := by
      obtain ⟨kind, ss, vv⟩ := xi.2
      cases kind <;> simp [regions, stringRegions, versionRegions] <;> omega
    exact Nat.mul_pos hr ih

theorem combinations_append_digit (vs : Vars) (xi : String × VarInfo) :
    combinations (vs ++ [xi]) = (regions xi.2).length * combinations vs := by
  simp only [combinations, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [prod_eq]
  simp [Nat.mul_comm]

theorem fold_acc (vs : Vars) (acc : Config) (k : Nat) :
    (vs.foldl step (acc, k)).1 = acc ++ (vs.foldl step ([], k)).1 := by
  induction vs generalizing acc k with
  | nil => simp
  | cons xi vs ih =>
    simp only [List.foldl_cons, step]
    have hi := ih (acc ++ [(xi.1, (regions xi.2)[k % (regions xi.2).length]!)])
      (k / (regions xi.2).length)
    calc
      _ = acc ++ [(xi.1, (regions xi.2)[k % (regions xi.2).length]!) ] ++
          (vs.foldl step ([], k / (regions xi.2).length)).1 := hi
      _ = acc ++ (vs.foldl step
          ([(xi.1, (regions xi.2)[k % (regions xi.2).length]!)],
            k / (regions xi.2).length)).1 := by
        rw [ih [(xi.1, (regions xi.2)[k % (regions xi.2).length]!) ]
          (k / (regions xi.2).length)]
        simp [List.append_assoc]

theorem decode_cons (xi : String × VarInfo) (vs : Vars) (k : Nat) :
    decode (xi :: vs) k =
      (xi.1, (regions xi.2)[k % (regions xi.2).length]!) :: decode vs (k / (regions xi.2).length) := by
  rw [decode_eq, List.foldl_cons, step, fold_acc]
  rw [← decode_eq vs (k / (regions xi.2).length)]
  simp

theorem fold_state (vs : Vars) (acc : Config) (k d : Nat) (hk : k < combinations vs) :
    vs.foldl step (acc, k + combinations vs * d) = (acc ++ decode vs k, d) := by
  induction vs generalizing acc k d with
  | nil =>
    have hk0 : k = 0 := by simpa [combinations] using hk
    subst k
    simp [decode, combinations]
  | cons xi vs ih =>
    rw [combinations_cons] at hk ⊢
    let rlen := (regions xi.2).length
    have hr : 0 < rlen := by
      dsimp [rlen]
      obtain ⟨kind, ss, vv⟩ := xi.2
      cases kind <;> simp [regions, stringRegions, versionRegions] <;> omega
    have hk' : k / rlen < combinations vs := by
      apply Nat.div_lt_of_lt_mul
      simpa [rlen] using hk
    have hmod : (k + rlen * combinations vs * d) % rlen = k % rlen := by
      rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hdiv : (k + rlen * combinations vs * d) / rlen =
        k / rlen + combinations vs * d := by
      rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ hr]
    simp only [List.foldl_cons, step]
    rw [hmod, hdiv]
    rw [ih (acc := acc ++ [(xi.1, (regions xi.2)[k % rlen]!)])
      (k := k / rlen) (d := d) hk']
    rw [decode_cons]
    simp [List.append_assoc, List.cons_append, rlen]

theorem decode_append_digit (vs : Vars) (xi : String × VarInfo) (k d : Nat)
    (hk : k < combinations vs) (hd : d < (regions xi.2).length) :
    decode (vs ++ [xi]) (k + combinations vs * d) =
      decode vs k ++ [(xi.1, (regions xi.2)[d]!)] := by
  rw [decode_eq, List.foldl_append, fold_state vs [] k d hk]
  have hr : 0 < (regions xi.2).length := by
    obtain ⟨kind, ss, vv⟩ := xi.2
    cases kind <;> simp [regions, stringRegions, versionRegions] <;> omega
  simp only [List.foldl_cons, step]
  rw [Nat.mod_eq_of_lt hd]
  simp [getElem!_pos (regions xi.2) d hd]

theorem append_index_decompose (vs : Vars) (xi : String × VarInfo) (n : Nat)
    (hn : n < combinations (vs ++ [xi])) :
    ∃ k d, k < combinations vs ∧ d < (regions xi.2).length ∧
      n = k + combinations vs * d := by
  rw [combinations_append_digit] at hn
  have hpos : 0 < combinations vs := combinations_pos vs
  refine ⟨n % combinations vs, n / combinations vs, Nat.mod_lt n hpos, ?_, ?_⟩
  · apply Nat.div_lt_of_lt_mul
    simpa [Nat.mul_comm] using hn
  · exact (Nat.mod_add_div n (combinations vs)).symm

theorem append_block_index_interval_iff (vs : Vars) (d n : Nat) :
    (∃ k, k < combinations vs ∧ n = k + combinations vs * d) ↔
      combinations vs * d ≤ n ∧ n < combinations vs * (d + 1) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Nat.mul_succ]
    omega
  · intro hn
    have hle : combinations vs * d ≤ n := hn.1
    refine ⟨n - combinations vs * d, ?_, ?_⟩
    · apply (Nat.sub_lt_iff_lt_add hle).2
      rw [Nat.mul_succ] at hn
      omega
    · rw [Nat.sub_add_cancel hle]

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.MixedRadix
