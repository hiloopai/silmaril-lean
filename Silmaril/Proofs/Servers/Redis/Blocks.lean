module

public import Silmaril.Servers.Redis.Blocks.Defs
public import Silmaril.Servers.Redis.Thms

public section

namespace Silmaril.Proofs.Servers.Redis

open Silmaril.Servers Silmaril.Servers.Redis
open scoped List

theorem runBlocks_eq_run (store : Store) (blocks : List Block) :
    runBlocks store blocks = run store blocks.flatten := by
  induction blocks generalizing store with
  | nil => rfl
  | cons first rest ih =>
    rw [List.flatten_cons, run_append]
    simp only [runBlocks, ih]

theorem blockAtomic_le_interleaved : blockAtomic ≤ interleaved := by
  rintro store blocks outcome ⟨valid, order, perm, hrun⟩
  refine ⟨order.flatten, ⟨valid, perm.flatten, ?_⟩, (runBlocks_eq_run store order).symm.trans hrun⟩
  exact fun block h => List.sublist_flatten_of_mem (perm.mem_iff.mpr h)

private def setFirst : Nat × Command := (0, .set [] [1])
private def setSecond : Nat × Command := (1, .set [] [2])
private def readBetween : Nat × Command := (2, .get [])

theorem interleaved_not_blockAtomic :
    ∃ blocks outcome, interleaved Store.empty blocks outcome ∧
      ¬ blockAtomic Store.empty blocks outcome := by
  let writes : Block := [setFirst, setSecond]
  let read : Block := [readBetween]
  let order : Block := [setFirst, readBetween, setSecond]
  refine ⟨[writes, read], run Store.empty order, ⟨order, ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · simp [writes, read, setFirst, setSecond, readBetween]
  · exact (List.Perm.swap ..).cons _
  · intro block h
    rcases List.mem_cons.mp h with rfl | h
    · exact .cons_cons _ (.cons _ (List.Sublist.refl _))
    · obtain rfl := List.mem_singleton.mp h
      exact .cons _ (.cons_cons _ (List.nil_sublist _))
  · rintro ⟨_, blocks, perm, hrun⟩
    cases blocks with
    | nil => simp at perm
    | cons first rest =>
      have hfirst := perm.subset (List.mem_cons_self (a := first) (l := rest))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfirst
      rcases hfirst with rfl | rfl
      · have hrest := perm.cons_inv.eq_singleton
        subst rest
        have h := congrArg (fun result : Observation => result.1.map State.Op.resp) hrun
        change [Reply.ok, .ok, .bulk [2]] = [.ok, .bulk [1], .ok] at h
        cases h
      · have hrest := (perm.trans (List.Perm.swap ..)).cons_inv.eq_singleton
        subst rest
        have h := congrArg (fun result : Observation => result.1.map State.Op.resp) hrun
        change [Reply.null, .ok, .ok] = [.ok, .bulk [1], .ok] at h
        cases h

end Silmaril.Proofs.Servers.Redis
