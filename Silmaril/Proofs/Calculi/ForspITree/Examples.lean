module

public import Silmaril.Calculi.ForspITree.Thms
public import Silmaril.Calculi.ForspMeta.Choice

public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp Elgot ForspMeta.Choice

theorem askTree :
    denote lang program =
      ITree.vis (.prim () program.store) (fun a => residual lang (Forsp.resume .nil [] a)) := by
  have hs : Step lang (fun _ _ _ => False) program
      (.more ⟨.force (.prim ()) .nil, program.store, []⟩) := .resolve (by decide) rfl
  exact (silent_step hs).trans (force_prim () .nil program.store [])

private theorem doneTree (st : ListStore String Nat Unit Nat) :
    denote lang ⟨.code .nil, st, []⟩ = ITree.ret (.ok st) :=
  silent_step Step.done

theorem askReturns (enabled : Bool) (v : Outcome String Nat Unit Nat) :
    Returns (spec enabled) (denote lang program) v ↔
      enabled = true ∧ (v = .ok { program.store with world := 1 } ∨
        v = .error (.primitive "refused", { program.store with world := 2 })) := by
  rw [askTree, returns_vis]
  cases enabled
  · simp [spec, ForspMeta.offered, replies]
  · simp only [spec, ForspMeta.offered, replies, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false, or_and_right, exists_or, exists_eq_left, true_and]
    simp [Forsp.resume, residual, classify, doneTree, eq_comm]

theorem askMayReturnAndDiverge :
    let again : PrimSpec String Nat Unit Nat := fun p s a => a = (.next, s) ∨ a = (.force (.prim p), s)
    Returns again (denote lang program) (.ok program.store) ∧
      MayDiverge again (denote lang program) := by
  constructor
  · rw [askTree, returns_vis]
    exact ⟨(.next, program.store), Or.inl rfl, by
      change Returns _ (denote lang _) _
      rw [doneTree, returns_ret]⟩
  · refine ⟨fun _ => denote lang program, rfl, fun _ => .inl ?_⟩
    refine ⟨(), program.store, _, (.force (.prim ()), program.store), askTree, Or.inr rfl, ?_⟩
    exact (force_prim () .nil program.store []).trans askTree.symm

end Silmaril.Calculi.ForspITree.Proofs
