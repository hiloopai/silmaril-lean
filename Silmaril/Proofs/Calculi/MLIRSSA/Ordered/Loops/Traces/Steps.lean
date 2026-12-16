module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Machine

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open _root_.SSA (Tree)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {M : Model D}
  {g : Scope V} {a b : Row V}

theorem denote_enter (body : Code D [a] (.control 2 :: a)) (k : Stack M b a) (p : Carry M a) :
    denote (enter body k p) = Tree.bind (Tree.dagger (round M (source M body)) p) k.apply := by
  rw [Tree.dagger_fix, round, Tree.bind_assoc, Tree.bind_assoc]
  simp only [Tree.ret_bind]
  rfl

theorem advance_eq (q : Config M b) :
    denote q = (advance q).elim Head.denote denote := by
  cases q with
  | eval code env s k =>
    cases code with
    | «yield» w => erw [denote, source, Tree.ret_bind]; rfl
    | prim f w next => erw [denote, source, Tree.bind_node]; rfl
    | choose w arms next =>
      erw [denote, source, advance]
      cases w.read .nil env
      erw [Tree.bind_assoc]
      rfl
    | feedback w body next =>
      erw [denote, source, Tree.bind_assoc, advance, Sum.elim_inr, denote_enter]
      rfl
  | answer r k =>
    cases k with
    | done => rfl
    | rest env next k =>
      cases r with
      | inl e => exact Tree.ret_bind (.inl e) k.apply
      | inr p => rfl
    | loop body k =>
      erw [denote, Stack.apply, advance]
      cases turn M r with
      | inl y => exact Tree.ret_bind y k.apply
      | inr p => exact (denote_enter body k p).symm

theorem first_sound {q : Config M b} {h : Head M b} (first : First q h) :
    denote q = h.denote := by
  induction first with
  | done eq => rw [advance_eq, ← Set.mem_singleton_iff.mp eq]; rfl
  | step eq _ ih => rw [advance_eq, ← Set.mem_singleton_iff.mp eq]; exact ih

theorem silent_iff_no_first (q : Config M b) : Silent q ↔ ¬ ∃ h, First q h := by
  constructor
  · rintro inf ⟨h, first⟩
    induction first with
    | done eq =>
      obtain ⟨_, step, _⟩ := inf.unfold
      cases (Set.mem_singleton_iff.mp eq).trans step
    | step eq _ ih =>
      obtain ⟨_, step, tail⟩ := inf.unfold
      cases Sum.inr.inj ((Set.mem_singleton_iff.mp eq).trans step)
      exact ih tail
  · intro hn
    refine InfiniteTrace.coinduct (fun x => ¬ ∃ h, First x h) ?_ hn
    intro x h
    cases eq : advance x with
    | inl head => exact (h ⟨head, .done eq.symm⟩).elim
    | inr y =>
      refine ⟨y, rfl, ?_⟩
      rintro ⟨head, first⟩
      exact h ⟨head, .step eq.symm first⟩

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
