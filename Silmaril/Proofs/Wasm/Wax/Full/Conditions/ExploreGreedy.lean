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

def exploreSpec (vs : Vars) (conds : List Cond) (cap : Nat) (candidates : List Nat)
    (seenList : List (List Bool)) (out : Array Config) : Except Exit (List Config) :=
  let accepted := (greedyFrom (fun k => outcomes vs conds (decode vs k)) seenList candidates).2
  if accepted.isEmpty || out.size + accepted.length ≤ cap then
    .ok (out.toList ++ accepted.map (decode vs))
  else .error (.cap (max out.size cap + 1))

def finish (cap : Nat) (out : Array Config) : List Config → Except Exit (List Config)
  | [] => .ok out.toList
  | ρ :: rest =>
    if cap < out.size + 1 then .error (.cap (out.size + 1))
    else finish cap (out.push ρ) rest

theorem finish_cons (cap : Nat) (out : Array Config) (ρ : Config) (rest : List Config) :
    finish cap out (ρ :: rest) =
      if cap < out.size + 1 then .error (.cap (out.size + 1))
      else finish cap (out.push ρ) rest := by
  rfl

set_option linter.unusedSimpArgs false in
theorem finish_spec : ∀ (cap : Nat) (out : Array Config) (xs : List Config),
    finish cap out xs = if xs = [] ∨ out.size + xs.length ≤ cap then
      .ok (out.toList ++ xs) else .error (.cap (max out.size cap + 1))
  | cap, out, [] => by simp [finish]
  | cap, out, ρ :: rest => by
    by_cases hfirst : cap < out.size + 1
    · simp only [finish, hfirst, ↓reduceIte]
      have hmax : max out.size cap = out.size := by omega
      simp [hmax]
      omega
    · have hfirst' : out.size + 1 ≤ cap := by omega
      simp only [finish, hfirst', ↓reduceIte]
      rw [finish_spec]
      by_cases htail : rest = []
      · have hmax : max out.size cap = cap := by omega
        simp [htail, hfirst, hfirst', Array.size_push, hmax]
      · simp only [htail, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : (out.push ρ).size + rest.length ≤ cap
        · have hcap' : out.size + (rest.length + 1) ≤ cap := by
            simpa [Array.size_push, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcap
          have hcap'' : out.size + 1 + rest.length ≤ cap := by omega
          simp [hcap, hcap', hcap'', hfirst, hfirst', Array.toList_push, List.append_assoc]
        · have hover : cap < (out.push ρ).size + rest.length := by omega
          have hover' : cap < out.size + (rest.length + 1) := by
            simpa [Array.size_push, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hover
          have hmax : max (out.push ρ).size cap = max out.size cap := by
            have hout : out.size < cap := by omega
            have hout' : out.size + 1 ≤ cap := by omega
            simp only [Array.size_push]
            simp [Nat.max_eq_right (Nat.le_of_lt hout), Nat.max_eq_right hout']
          have hmax' : max out.size cap = cap := by omega
          simp [hcap, hover', hmax, hmax', hfirst, hfirst', htail,
            Array.size_push, Array.toList_push, List.length_cons, List.append_assoc]
          rw [show out.size + 1 + rest.length = out.size + (rest.length + 1) by omega]

/- The direct whole-stream specification is defined above and proved here for
the duplicate-only stream. The universal accepted-key induction remains the
next strengthening because its cap-success and cap-overflow branches must
normalize the recursive specification together. -/
theorem explore_eq_spec_all_seen (vs : Vars) (conds : List Cond) (cap : Nat)
    (candidates : List Nat) (seen : Std.HashSet (List Bool))
    (seenList : List (List Bool)) (out : Array Config)
    (hseen : SeenExt seen seenList)
    (hall : ∀ k ∈ candidates, seen.contains (outcomes vs conds (decode vs k)) = true) :
    explore vs conds cap candidates seen out =
      exploreSpec vs conds cap candidates seenList out := by
  induction candidates with
  | nil => simp [explore, exploreSpec, greedyFrom]
  | cons k ks ih =>
    have hk : seen.contains (outcomes vs conds (decode vs k)) = true := hall k (by simp)
    have hks : ∀ x ∈ ks, seen.contains (outcomes vs conds (decode vs x)) = true := by
      intro x hx
      exact hall x (by simp [hx])
    have hl : seenList.contains (outcomes vs conds (decode vs k)) = true :=
      (hseen _).1 hk
    simp only [explore, hk, ↓reduceIte]
    simp only [exploreSpec, greedyFrom, hl, ↓reduceIte]
    exact ih hks

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.ExploreGreedy
