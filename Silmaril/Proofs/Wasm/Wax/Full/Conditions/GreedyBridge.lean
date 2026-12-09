module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.GreedyBridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

theorem explore_seen_constant_append (vs : Vars) (conds : List Cond) (cap : Nat)
    (block suffix : List Nat) (v : List Bool) (seen : Std.HashSet (List Bool))
    (out : Array Config)
    (hseen : seen.contains v = true)
    (hconst : ∀ k ∈ block, outcomes vs conds (decode vs k) = v) :
    explore vs conds cap (block ++ suffix) seen out = explore vs conds cap suffix seen out := by
  induction block with
  | nil => rfl
  | cons k ks ih =>
    have hk : seen.contains (outcomes vs conds (decode vs k)) = true := by
      rw [hconst k (by simp), hseen]
    have hks : ∀ x ∈ ks, outcomes vs conds (decode vs x) = v := by
      intro x hx
      exact hconst x (by simp [hx])
    simp only [explore, hk, ↓reduceIte, List.cons_append]
    exact ih hks

theorem explore_seen_constant (vs : Vars) (conds : List Cond) (cap : Nat)
    (block : List Nat) (v : List Bool) (seen : Std.HashSet (List Bool))
    (out : Array Config)
    (hseen : seen.contains v = true)
    (hconst : ∀ k ∈ block, outcomes vs conds (decode vs k) = v) :
    explore vs conds cap block seen out = explore vs conds cap [] seen out := by
  simpa using explore_seen_constant_append vs conds cap block [] v seen out hseen hconst

theorem explore_greedy_constant_skip (vs : Vars) (conds : List Cond) (cap : Nat)
    (block : List Nat) (v : List Bool) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config)
    (hseen : seen.contains v = true) (hseenList : seenList.contains v = true)
    (hconst : ∀ k ∈ block, outcomes vs conds (decode vs k) = v) :
    explore vs conds cap block seen out = explore vs conds cap [] seen out ∧
      greedyFrom (fun k => outcomes vs conds (decode vs k)) seenList block =
        (seenList, []) := by
  constructor
  · exact explore_seen_constant vs conds cap block v seen out hseen hconst
  · cases block with
    | nil => rfl
    | cons k ks =>
      have hk : outcomes vs conds (decode vs k) = v := hconst k (by simp)
      have hks : ∀ x ∈ ks, outcomes vs conds (decode vs x) =
          outcomes vs conds (decode vs k) := by
        intro x hx
        rw [hconst x (by simp [hx]), hk]
      exact greedyFrom_seen_block
        (fun k => outcomes vs conds (decode vs k)) seenList
        (by simpa [hk] using hseenList) hks

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.GreedyBridge
