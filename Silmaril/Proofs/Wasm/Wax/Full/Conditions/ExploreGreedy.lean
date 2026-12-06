module

public import Silmaril.Wasm.Wax.Full.Conditions.PrunedGuarantees

@[expose] public section

/-! This bridge relates one production `explore` transition to the matching
`greedyFrom` transition. `SeenExt` records extensional agreement between the
HashSet and list representations, and `seenExt_insert` proves that agreement
after both insert and cons updates. The success theorem takes the recursive
suffix results and a real one-entry cap bound. The overflow theorem follows the
production cap check exactly. This draft stops before a certified whole-stream
algorithm or a proof that mixed-radix blocks have constant guard outcomes. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

def SeenExt (seen : Std.HashSet (List Bool)) (seenList : List (List Bool)) : Prop :=
  ∀ v, seen.contains v = true ↔ seenList.contains v = true

theorem seenExt_insert (seen : Std.HashSet (List Bool)) (seenList : List (List Bool))
    (v : List Bool) (h : SeenExt seen seenList) :
    SeenExt (seen.insert v) (v :: seenList) := by
  intro w
  rw [Std.HashSet.contains_insert]
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_cons]
  constructor
  · intro hw
    rcases hw with hEq | hw
    · exact Or.inl hEq.symm
    · exact Or.inr ((h w).1 hw)
  · intro hw
    rcases hw with hEq | hw
    · exact Or.inl hEq.symm
    · exact Or.inr ((h w).2 hw)

theorem explore_step_seen (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (out : Array Config) (v : List Bool)
    (seenList : List (List Bool)) (hseen : SeenExt seen seenList)
    (hlist : seenList.contains v = true)
    (hkey : outcomes vs conds (decode vs k) = v) :
    explore vs conds cap (k :: suffix) seen out =
      explore vs conds cap suffix seen out := by
  have hseen' : seen.contains (outcomes vs conds (decode vs k)) = true :=
    by rw [hkey]; exact (hseen v).2 hlist
  simp [explore, hseen']

theorem explore_step_success (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config) (v : List Bool)
    (seen' : List (List Bool)) (accepted : List Nat)
    (hseen : SeenExt seen seenList)
    (hkey : outcomes vs conds (decode vs k) = v)
    (hmem : seen.contains v = false)
    (hcap : out.size + 1 ≤ cap)
    (hrest : explore vs conds cap suffix (seen.insert v) (out.push (decode vs k)) =
      .ok ((out.push (decode vs k)).toList ++ accepted.map (decode vs)))
    (hgreedy : greedyFrom (fun k => outcomes vs conds (decode vs k))
      (v :: seenList) suffix = (seen', accepted)) :
    explore vs conds cap (k :: suffix) seen out =
      .ok (out.toList ++ (decode vs k) :: accepted.map (decode vs)) ∧
      greedyFrom (fun k => outcomes vs conds (decode vs k)) seenList (k :: suffix) =
        (seen', k :: accepted) := by
  have hk : outcomes vs conds (decode vs k) = v := hkey
  have hmem' : seen.contains (outcomes vs conds (decode vs k)) = false := by
    rw [hk]
    exact hmem
  have hcap' : ¬ cap < out.size + 1 := by omega
  constructor
  · simp only [explore]
    rw [hk]
    simp [hmem, hcap']
    simp [hrest, Array.toList_push, List.append_assoc]
  · have hlist : seenList.contains v = false := by
      cases hv : seenList.contains v with
      | false => rfl
      | true =>
        have hbad : seen.contains v = true := (hseen v).2 hv
        rw [hmem] at hbad
        cases hbad
    have hkey' : (fun k => outcomes vs conds (decode vs k)) k = v := hkey
    simp only [greedyFrom, hkey', hlist]
    simp [hgreedy]

theorem explore_step_overflow (vs : Vars) (conds : List Cond) (cap : Nat)
    (k : Nat) (suffix : List Nat) (seen : Std.HashSet (List Bool))
    (out : Array Config) (v : List Bool)
    (hkey : outcomes vs conds (decode vs k) = v)
    (hmem : seen.contains v = false)
    (hover : cap < out.size + 1) :
    explore vs conds cap (k :: suffix) seen out = .error (.cap (out.size + 1)) := by
  have hk : outcomes vs conds (decode vs k) = v := hkey
  have hmem' : seen.contains (outcomes vs conds (decode vs k)) = false := by
    rw [hk]
    exact hmem
  simp only [explore]
  rw [hk]
  simp [hmem, hover]

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy
