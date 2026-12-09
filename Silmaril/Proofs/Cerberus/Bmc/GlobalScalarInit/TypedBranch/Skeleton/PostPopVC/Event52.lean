module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52.Defs
import all Init.Data.Nat.ToString

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Event52

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay
open Scoped (notTerm)
open Scoped.Event52

private theorem digits : "0".toNat? = some 0 ∧ "1".toNat? = some 1 ∧
    "2".toNat? = some 2 ∧ "3".toNat? = some 3 ∧ "4".toNat? = some 4 ∧ "5".toNat? = some 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    rw [String.toNat?_eq_some_ofDigitChars (by rw [String.isNat_iff]; decide +kernel)] <;>
    decide +kernel

theorem range_iff (m : Model) : InRange m ↔ m.rfInv 2 < 6 := by
  change m.rfInv ("2".toNat?.getD _) < 6 ↔ _
  rw [digits.2.2.1]
  rfl

private theorem test_eq {m : Model} {i : String} {n : Nat} (h : i.toNat? = some n) :
    eval m (test i) ↔ eventDenote m Scoped.Event46.rfEvent = n := by
  change (∃ j, i.toNat? = some j ∧ eventDenote m Scoped.Event46.rfEvent = j) ↔ _
  simp [h, eq_comm]

private theorem excluded {r : Scoped.Result} {m : Model} {ref : Nat} {i : String} {n : Nat}
    (h : meaning r.terms ref = some (notTerm (test i))) (read : i.toNat? = some n)
    (negative : Replay.Holds r.terms m ref) : eventDenote m Scoped.Event46.rfEvent ≠ n := by
  obtain ⟨s, hs, hv⟩ := negative
  rw [h] at hs
  cases hs
  exact fun eq => hv ((test_eq read).mpr eq)

theorem conflict_of_frontier {r : Scoped.Result} {m : Model} {wire sidecar : ByteArray}
    (site : Linked r wire sidecar) (range : InRange m) (frontier : FrontierHolds r.terms m)
    (assumptions : locals.Holds r.terms m) : False := by
  obtain ⟨d0,d1,d2,d3,d4,d5⟩ := digits
  have h0 := excluded site.neg0 d0 (frontier.at54 assumptions)
  have h1 := excluded site.neg1 d1 (assumptions (310,7611) (by simp [locals]))
  have h2 := excluded site.neg2 d2 (frontier.at311 assumptions)
  have h3 := excluded site.neg3 d3 (assumptions (344,7597) (by simp [locals]))
  have h4 := excluded site.neg4 d4 (assumptions (345,7613) (by simp [locals]))
  have h5 := excluded site.neg5 d5 (frontier.at346 assumptions)
  unfold InRange at range
  omega

theorem clause_of_frontier {r : Scoped.Result} {m : Model} {wire sidecar : ByteArray}
    (site : Linked r wire sidecar) (range : InRange m) (frontier : FrontierHolds r.terms m) :
    Replay.Holds r.terms m 7614 := by
  refine ⟨_,site.result,?_⟩
  change eval m (test "1") ∨ eval m (test "3") ∨ eval m (test "4") ∨ False
  by_contra no
  apply conflict_of_frontier site range frontier
  intro p hp
  simp only [locals, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨_,site.neg1,fun yes => no (Or.inl yes)⟩
  · exact ⟨_,site.neg3,fun yes => no (Or.inr (Or.inl yes))⟩
  · exact ⟨_,site.neg4,fun yes => no (Or.inr (Or.inr (Or.inl yes)))⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Event52
