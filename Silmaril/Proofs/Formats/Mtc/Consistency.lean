module

public import Silmaril.Formats.Mtc.Defs
public import Silmaril.Proofs.Formats.Mtc.Tree

/-! Subtree consistency proofs (§4.3) and tree-head consistency: completeness and soundness up
to a hash collision. -/

public section

set_option autoImplicit false

namespace Silmaril.Proofs.Formats.Mtc

open Silmaril.Formats.Mtc

theorem reconstruct_cons {H : HashFn} {n lo hi : Nat} {known : Bool} {node c : Digest}
    {rest : List Digest} :
    reconstruct H n lo hi known node (c :: rest) =
      if lo = 0 ∧ hi = n then (if !known ∧ rest = [] then some (c, c) else none)
      else if n ≤ 1 then none
      else if hi ≤ splitPoint n then
        (reconstruct H (splitPoint n) lo hi known node rest).map fun r => (r.1, hashNode H r.2 c)
      else if splitPoint n ≤ lo then
        (reconstruct H (n - splitPoint n) (lo - splitPoint n) (hi - splitPoint n) known node
          rest).map fun r => (r.1, hashNode H c r.2)
      else if lo = 0 then
        (reconstruct H (n - splitPoint n) 0 (hi - splitPoint n) false node rest).map fun r =>
          (hashNode H c r.1, hashNode H c r.2)
      else none := rfl

theorem subproofFuel_succ {H : HashFn} {fuel : Nat} {entries : List Bytes} {lo hi : Nat}
    {known : Bool} :
    subproofFuel H (fuel + 1) entries lo hi known =
      if lo = 0 ∧ hi = entries.length then (if known then [] else [mth H entries])
      else if entries.length ≤ 1 then []
      else if hi ≤ splitPoint entries.length then
        mth H (entries.drop (splitPoint entries.length)) ::
          subproofFuel H fuel (entries.take (splitPoint entries.length)) lo hi known
      else if splitPoint entries.length ≤ lo then
        mth H (entries.take (splitPoint entries.length)) ::
          subproofFuel H fuel (entries.drop (splitPoint entries.length))
            (lo - splitPoint entries.length) (hi - splitPoint entries.length) known
      else mth H (entries.take (splitPoint entries.length)) ::
          subproofFuel H fuel (entries.drop (splitPoint entries.length)) 0
            (hi - splitPoint entries.length) false := rfl

/-- The honest `SUBTREE_SUBPROOF` reconstructs the subtree hash and the root hash. -/
theorem reconstruct_subproof (H : HashFn) (node : Digest) :
    ∀ (fuel : Nat) (entries : List Bytes) (lo hi : Nat) (known : Bool),
      entries.length ≤ fuel → lo < hi → hi ≤ entries.length → ceilPow2 (hi - lo) ∣ lo →
      (known = false → lo = 0) → (known = true → node = mth H (seg entries lo hi)) →
      reconstruct H entries.length lo hi known node (subproofFuel H fuel entries lo hi known) =
        some (mth H (seg entries lo hi), mth H entries) := by
  intro fuel
  induction fuel with
  | zero => intro entries lo hi _ enough lt le; omega
  | succ fuel ih =>
    intro entries lo hi known enough lt le aligned unknown nodeEq
    rw [subproofFuel_succ]
    by_cases root : lo = 0 ∧ hi = entries.length
    · rw [ite_eq_left root]
      obtain ⟨rfl, rfl⟩ := root
      rw [seg_root] at nodeEq ⊢
      cases known
      · simp [reconstruct]
      · simp [reconstruct, nodeEq]
    have two : 2 ≤ entries.length := by omega
    have spec := splitPoint_spec two
    have pos := splitPoint_pos entries.length
    rw [ite_eq_right root, ite_eq_right (by omega)]
    by_cases left : hi ≤ splitPoint entries.length
    · rw [ite_eq_left left, reconstruct_cons, ite_eq_right root, ite_eq_right (by omega),
        ite_eq_left left]
      have length : (entries.take (splitPoint entries.length)).length =
          splitPoint entries.length := by simp; omega
      have := ih (entries.take (splitPoint entries.length)) lo hi known (by omega) lt
        (by omega) aligned unknown (by rw [seg_left left]; exact nodeEq)
      rw [length, seg_left left] at this
      rw [this, mth_split H two]
      rfl
    rw [ite_eq_right left]
    by_cases right : splitPoint entries.length ≤ lo
    · rw [ite_eq_left right, reconstruct_cons, ite_eq_right root, ite_eq_right (by omega),
        ite_eq_right left, ite_eq_left right]
      have length : (entries.drop (splitPoint entries.length)).length =
          entries.length - splitPoint entries.length := by simp
      have := ih (entries.drop (splitPoint entries.length)) (lo - splitPoint entries.length)
        (hi - splitPoint entries.length) known (by omega) (by omega) (by omega)
        (aligned_right two le lt aligned right) (fun k => by have := unknown k; omega)
        (by rw [seg_right right]; exact nodeEq)
      rw [length, seg_right right] at this
      rw [this, mth_split H two]
      rfl
    have zero := straddle_start two aligned (by omega) (by omega)
    subst zero
    rw [ite_eq_right right, reconstruct_cons, ite_eq_right root, ite_eq_right (by omega),
      ite_eq_right left, ite_eq_right right, ite_eq_left rfl]
    have length : (entries.drop (splitPoint entries.length)).length =
        entries.length - splitPoint entries.length := by simp
    have := ih (entries.drop (splitPoint entries.length)) 0 (hi - splitPoint entries.length)
      false (by omega) (by omega) (by omega) (Nat.dvd_zero _) (fun _ => rfl) (by simp)
    rw [length] at this
    rw [this, mth_split H two]
    simp only [Option.map_some, seg, Nat.sub_zero, List.drop_zero]
    rw [mth_take_split H two (by omega) le]

/-- Soundness of the recursive §4.3.2 verifier: if the proof leads to the root hash of
`entries`, the subtree hash it reconstructs is the hash of `entries[lo:hi]`, unless `H` has a
collision. -/
theorem reconstruct_sound {H : HashFn} {node : Digest} :
    ∀ {proof : List Digest} {entries : List Bytes} {n lo hi : Nat} {known : Bool} {fr : Digest},
      entries.length = n → hi ≤ n →
      reconstruct H n lo hi known node proof = some (fr, mth H entries) →
        fr = mth H (seg entries lo hi) ∨ HashCollision H
  | [], entries, n, lo, hi, known, fr, length, _, accepted => by
    simp only [reconstruct] at accepted
    split at accepted
    · rename_i root
      obtain ⟨-, rfl, rfl⟩ := root
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, same⟩ := accepted
      exact .inl (by rw [← length, seg_root, same])
    · cases accepted
  | c :: rest, entries, n, lo, hi, known, fr, length, le, accepted => by
    subst length
    rw [reconstruct_cons] at accepted
    split at accepted
    · rename_i root
      obtain ⟨rfl, rfl⟩ := root
      split at accepted
      · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, same⟩ := accepted
        exact .inl (by rw [seg_root, same])
      · cases accepted
    rename_i root
    split at accepted
    · cases accepted
    have two : 2 ≤ entries.length := by omega
    have spec := splitPoint_spec two
    have pos := splitPoint_pos entries.length
    rw [mth_split H two] at accepted
    split at accepted
    · rename_i left
      obtain ⟨⟨f, s⟩, inner, same⟩ := Option.map_eq_some_iff.mp accepted
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, same⟩ := same
      rcases hashNode_eq_or_collision same with ⟨rfl, -⟩ | collision
      · rcases reconstruct_sound (by simp; omega) left inner with found | collision
        · exact .inl (by rw [found, seg_left left])
        · exact .inr collision
      · exact .inr collision
    split at accepted
    · rename_i right
      obtain ⟨⟨f, s⟩, inner, same⟩ := Option.map_eq_some_iff.mp accepted
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, same⟩ := same
      rcases hashNode_eq_or_collision same with ⟨-, rfl⟩ | collision
      · rcases reconstruct_sound (by simp) (by omega) inner with found | collision
        · exact .inl (by rw [found, seg_right right])
        · exact .inr collision
      · exact .inr collision
    split at accepted
    · rename_i notLeft notRight zero
      subst zero
      obtain ⟨⟨f, s⟩, inner, same⟩ := Option.map_eq_some_iff.mp accepted
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, same⟩ := same
      rcases hashNode_eq_or_collision same with ⟨rfl, rfl⟩ | collision
      · rcases reconstruct_sound (by simp) (by omega) inner with found | collision
        · refine .inl ?_
          rw [found]
          simp only [seg, Nat.sub_zero, List.drop_zero]
          rw [mth_take_split H two (by omega) le]
        · exact .inr collision
      · exact .inr collision
    · cases accepted

theorem verifySubtreeConsistency_eq {H : HashFn} {sub : Subtree} {n : Nat}
    {nodeHash rootHash : Digest} {proof : List Digest} :
    verifySubtreeConsistency H sub n nodeHash rootHash proof = true ↔
      sub.Valid ∧ sub.stop ≤ n ∧
        reconstruct H n sub.start sub.stop true nodeHash proof.reverse =
          some (nodeHash, rootHash) := by
  simp [verifySubtreeConsistency]

theorem verifySubtreeConsistency_complete (H : HashFn) {entries : List Bytes} {sub : Subtree}
    {n : Nat} (valid : sub.Valid) (le : sub.stop ≤ n) (fits : n ≤ entries.length) :
    verifySubtreeConsistency H sub n (subtreeHash H entries sub) (mth H (entries.take n))
      (subtreeConsistencyProof H entries sub n) = true := by
  have length : (entries.take n).length = n := by simp; omega
  have window : seg (entries.take n) sub.start sub.stop = Silmaril.Formats.Mtc.window entries sub := by
    rw [seg_left le]; rfl
  rw [verifySubtreeConsistency_eq]
  refine ⟨valid, le, ?_⟩
  unfold subtreeConsistencyProof subtreeHash
  simp only [List.reverse_reverse]
  have := reconstruct_subproof H (mth H (Silmaril.Formats.Mtc.window entries sub)) _
    (entries.take n) sub.start sub.stop true (Nat.le_refl _) valid.1 (by omega)
    (Nat.dvd_of_mod_eq_zero valid.2) (by simp) (fun _ => by rw [window])
  rw [window] at this
  simpa only [length] using this

theorem verifySubtreeConsistency_sound {H : HashFn} {entries : List Bytes} {sub : Subtree}
    {n : Nat} {nodeHash : Digest} {proof : List Digest}
    (accepted : verifySubtreeConsistency H sub n nodeHash (mth H (entries.take n)) proof = true)
    (fits : n ≤ entries.length) :
    nodeHash = subtreeHash H entries sub ∨ HashCollision H := by
  obtain ⟨-, le, rebuilt⟩ := verifySubtreeConsistency_eq.mp accepted
  rcases reconstruct_sound (by simp; omega) le rebuilt with found | collision
  · exact .inl (by rw [found, seg_left le]; rfl)
  · exact .inr collision

theorem verifyConsistency_complete (H : HashFn) {entries : List Bytes} {n1 n2 : Nat}
    (le : n1 ≤ n2) (fits : n2 ≤ entries.length) :
    verifyConsistency H n1 n2 (mth H (entries.take n1)) (mth H (entries.take n2))
      (consistencyProof H entries n1 n2) = true := by
  unfold verifyConsistency consistencyProof
  split
  · rename_i zero; subst zero; simp [mth_nil]
  · rename_i pos
    have := verifySubtreeConsistency_complete H (sub := ⟨0, n1⟩) (valid_zero (by omega)) le fits
    simpa [subtreeHash, window, Subtree.size] using this

/-- Soundness: a consistency proof to the tree head of `entries` of size `n2` proves the root
hash of its first `n1` entries, unless `H` has a collision. -/
theorem verifyConsistency_sound {H : HashFn} {entries : List Bytes} {n1 n2 : Nat}
    {oldRoot : Digest} {proof : List Digest}
    (accepted : verifyConsistency H n1 n2 oldRoot (mth H (entries.take n2)) proof = true)
    (fits : n2 ≤ entries.length) : oldRoot = mth H (entries.take n1) ∨ HashCollision H := by
  unfold verifyConsistency at accepted
  split at accepted
  · rename_i zero; subst zero
    simp only [decide_eq_true_eq] at accepted
    exact .inl (by rw [accepted.2]; rfl)
  · rcases verifySubtreeConsistency_sound accepted fits with found | collision
    · exact .inl (by simpa [subtreeHash, window, Subtree.size] using found)
    · exact .inr collision

/-- Append-only: if a consistency proof relates the tree heads of two logs, the older log is a
prefix of the newer one, unless `H` has a collision. -/
theorem verifyConsistency_prefix {H : HashFn} {old new : List Bytes} {proof : List Digest}
    (accepted : verifyConsistency H old.length new.length (mth H old) (mth H new) proof = true) :
    old <+: new ∨ HashCollision H := by
  have := verifyConsistency_sound (entries := new) (by rwa [List.take_length]) (Nat.le_refl _)
  rcases this with same | collision
  · rcases mth_eq_or_collision H (old.length + new.length) _ _ (by omega)
      (by simp) same with eq | collision
    · exact .inl (eq ▸ List.take_prefix _ _)
    · exact .inr collision
  · exact .inr collision

end Silmaril.Proofs.Formats.Mtc
