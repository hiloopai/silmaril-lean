module

public import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

abbrev SeenExt := Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.SeenExt

def exploreKey (vs : Vars) (conds : List Cond) : Nat → List Bool :=
  fun k => outcomes vs conds (decode vs k)

theorem seenExt_insert (seen : Std.HashSet (List Bool)) (seenList : List (List Bool))
    (v : List Bool) (h : SeenExt seen seenList) :
    SeenExt (seen.insert v) (v :: seenList) :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.seenExt_insert seen seenList v h

theorem explore_step_seen (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (out : Array Config) (v : List Bool)
    (hseen : seen.contains v = true) (hkey : exploreKey vs conds k = v) :
    explore vs conds cap (k :: suffix) seen out = explore vs conds cap suffix seen out :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_step_seen
    vs conds cap k suffix seen out v hseen hkey

theorem explore_step_success (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config) (v : List Bool)
    (seen' : List (List Bool)) (accepted : List Nat)
    (hseen : SeenExt seen seenList) (hkey : exploreKey vs conds k = v)
    (hmem : seen.contains v = false) (hlist : seenList.contains v = false)
    (hcap : out.size + 1 ≤ cap)
    (hrest : explore vs conds cap suffix (seen.insert v) (out.push (decode vs k)) =
      .ok ((out.push (decode vs k)).toList ++ accepted.map (decode vs)))
    (hgreedy : greedyFrom (exploreKey vs conds) (v :: seenList) suffix =
      (seen', accepted)) :
    explore vs conds cap (k :: suffix) seen out =
      .ok (out.toList ++ (decode vs k) :: accepted.map (decode vs)) ∧
      greedyFrom (exploreKey vs conds) seenList (k :: suffix) = (seen', k :: accepted) :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_step_success
    vs conds cap k suffix seen seenList out v seen' accepted hseen hkey hmem hlist hcap
      hrest hgreedy

theorem explore_step_overflow (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (out : Array Config) (v : List Bool)
    (hkey : exploreKey vs conds k = v) (hmem : seen.contains v = false)
    (hover : cap < out.size + 1) :
    explore vs conds cap (k :: suffix) seen out = .error (.cap (out.size + 1)) :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_step_overflow
    vs conds cap k suffix seen out v hkey hmem hover

end Silmaril.Wasm.Wax.Full.Conditions
