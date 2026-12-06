module

public import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees
import Silmaril.Proofs.Wasm.Wax.Full.Conditions.GreedyBridge

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

/-- A production `explore` block whose outcome key is already seen skips every
item before an arbitrary suffix. -/
theorem explore_seen_constant_append (vs : Vars) (conds : List Cond) (cap : Nat)
    (block suffix : List Nat) (v : List Bool) (seen : Std.HashSet (List Bool))
    (out : Array Config)
    (hseen : seen.contains v = true)
    (hconst : ∀ k ∈ block, outcomes vs conds (decode vs k) = v) :
    explore vs conds cap (block ++ suffix) seen out = explore vs conds cap suffix seen out :=
  Proofs.Wasm.Wax.Full.Conditions.GreedyBridge.explore_seen_constant_append
    vs conds cap block suffix v seen out hseen hconst

/-- A production `explore` block whose outcome key is already seen skips every
item, matching `greedyFrom` on the same certified constant key. -/
theorem explore_greedy_constant_skip (vs : Vars) (conds : List Cond) (cap : Nat)
    (block : List Nat) (v : List Bool) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config)
    (hseen : seen.contains v = true) (hseenList : seenList.contains v = true)
    (hconst : ∀ k ∈ block, outcomes vs conds (decode vs k) = v) :
    explore vs conds cap block seen out = explore vs conds cap [] seen out ∧
      greedyFrom (fun k => outcomes vs conds (decode vs k)) seenList block =
        (seenList, []) :=
  Proofs.Wasm.Wax.Full.Conditions.GreedyBridge.explore_greedy_constant_skip
    vs conds cap block v seen seenList out hseen hseenList hconst

end Silmaril.Wasm.Wax.Full.Conditions
