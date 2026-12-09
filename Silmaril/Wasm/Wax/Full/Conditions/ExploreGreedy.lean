module

public import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

abbrev exploreSpec := Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.exploreSpec
abbrev finish := Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.finish

theorem finish_cons (cap : Nat) (out : Array Config) (ρ : Config) (rest : List Config) :
    finish cap out (ρ :: rest) =
      if cap < out.size + 1 then .error (.cap (out.size + 1))
      else finish cap (out.push ρ) rest :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.finish_cons cap out ρ rest

theorem finish_spec (cap : Nat) (out : Array Config) (xs : List Config) :
    finish cap out xs = if xs = [] ∨ out.size + xs.length ≤ cap then
      .ok (out.toList ++ xs) else .error (.cap (max out.size cap + 1)) :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.finish_spec cap out xs

theorem greedyAcceptSnd {α β : Type} [BEq β]
    (key : α → β) (seenList : List β) (k : α) (ks : List α)
    (hmem : seenList.contains (key k) = false) :
    (greedyFrom key seenList (k :: ks)).2 =
      k :: (greedyFrom key (key k :: seenList) ks).2 :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.greedyAcceptSnd
    key seenList k ks hmem

abbrev SeenExt := Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.SeenExt

theorem seenExt_insert (seen : Std.HashSet (List Bool)) (seenList : List (List Bool))
    (v : List Bool) (h : SeenExt seen seenList) :
    SeenExt (seen.insert v) (v :: seenList) :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.seenExt_insert seen seenList v h

theorem explore_step_seen (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (out : Array Config) (v : List Bool) (seenList : List (List Bool))
    (hseen : SeenExt seen seenList) (hlist : seenList.contains v = true)
    (hkey : outcomes vs conds (decode vs k) = v) :
    explore vs conds cap (k :: suffix) seen out = explore vs conds cap suffix seen out :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_step_seen
    vs conds cap k suffix seen out v seenList hseen hlist hkey

theorem explore_step_success (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config) (v : List Bool)
    (seen' : List (List Bool)) (accepted : List Nat)
    (hseen : SeenExt seen seenList) (hkey : outcomes vs conds (decode vs k) = v)
    (hmem : seen.contains v = false)
    (hcap : out.size + 1 ≤ cap)
    (hrest : explore vs conds cap suffix (seen.insert v) (out.push (decode vs k)) =
      .ok ((out.push (decode vs k)).toList ++ accepted.map (decode vs)))
    (hgreedy : greedyFrom (fun k => outcomes vs conds (decode vs k)) (v :: seenList) suffix =
      (seen', accepted)) :
    explore vs conds cap (k :: suffix) seen out =
      .ok (out.toList ++ (decode vs k) :: accepted.map (decode vs)) ∧
      greedyFrom (fun k => outcomes vs conds (decode vs k)) seenList (k :: suffix) =
        (seen', k :: accepted) :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_step_success
    vs conds cap k suffix seen seenList out v seen' accepted hseen hkey hmem hcap
      hrest hgreedy

theorem explore_step_overflow (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (out : Array Config) (v : List Bool)
    (hkey : outcomes vs conds (decode vs k) = v) (hmem : seen.contains v = false)
    (hover : cap < out.size + 1) :
    explore vs conds cap (k :: suffix) seen out = .error (.cap (out.size + 1)) :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_step_overflow
    vs conds cap k suffix seen out v hkey hmem hover

theorem explore_eq_spec_all_seen (vs : Vars) (conds : List Cond) (cap : Nat)
    (candidates : List Nat) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config)
    (hseen : SeenExt seen seenList)
    (hall : ∀ k ∈ candidates, seen.contains (outcomes vs conds (decode vs k)) = true) :
    explore vs conds cap candidates seen out =
      exploreSpec vs conds cap candidates seenList out :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_eq_spec_all_seen
    vs conds cap candidates seen seenList out hseen hall

theorem explore_eq_finish_greedy (vs : Vars) (conds : List Cond) (cap : Nat)
    (candidates : List Nat) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config)
    (hseen : SeenExt seen seenList) :
    explore vs conds cap candidates seen out =
      finish cap out ((greedyFrom (fun k => outcomes vs conds (decode vs k)) seenList candidates).2.map
        (decode vs)) :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_eq_finish_greedy
    vs conds cap candidates seen seenList out hseen

theorem explore_eq_spec (vs : Vars) (conds : List Cond) (cap : Nat)
    (candidates : List Nat) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config)
    (hseen : SeenExt seen seenList) :
    explore vs conds cap candidates seen out =
      exploreSpec vs conds cap candidates seenList out :=
  Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy.explore_eq_spec
    vs conds cap candidates seen seenList out hseen

end Silmaril.Wasm.Wax.Full.Conditions
