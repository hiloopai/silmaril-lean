module

import Silmaril.SSA.StageOccupied.Thms
import all tests.ssa.«stage-occupied».Heap
import all tests.ssa.«stage-occupied».Trace
import all tests.ssa.«stage-occupied».Reach
import Silmaril.SSA.StageForward.Entry.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.StandardLazyBack.Heap.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Occupied marked moves on Neel Krishnaswami's standard SC heap.
The body returns its input as feedback. The lower observer can change
its heap at address 0, and cannot collect any result. -/
namespace SSA.Pool.StageOccupied.Example
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D S M R Y J J₀ Code)
open SSA.Pool.StageForward.Client (C one YN zero inside fit)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open StageForward (LazySt)
open StagePrefix (flagged)

theorem switches {θ pre gh y l} {w v : Heap ℕ} (hw : w = emp ∨ w = cell) (hv : v = emp ∨ v = cell)
    (a : At θ pre gh y (after w) l) :
    ∃ π z l', T.move (flagged l true) true (flagged l' true) ∧ At π pre gh z (after v) l' := by
  have response := quietEdge E fz Heap.dom D Rs F (Sum.map id id) (Tree.go c) (StageLink.Jr D J)
    forward θ pre gh y D cleared cleared (after w).2.2 (after v).2.2 ∅ ∅ .quiet (piece w) l true
    a (clearFit w) .quiet (side w v hv) (lower w v hv) rfl rfl (.quiet rfl) ⟨_, clearFit v⟩
    (Finset.disjoint_empty_left _) occ
  rw [show (piece w).1 = w from rfl, reservation w hw] at response
  obtain ⟨π, z, l', edge, _, _, _, _, _, _, _, _, _, dst⟩ := response
  exact ⟨π, z, l', (StagePrefix.gate_move_iff (b := true)).mpr ⟨edge, .inl rfl⟩, dst⟩

theorem changed : (old cell).prod ≠ (old emp).prod :=
  fun h => nonempty (congrArg Prod.fst h)

/-- A concrete productive path. After a prior mark and feedback, both
pools can alternate the two different heaps at every marked move. -/
theorem productive :
    ∃ θ pre gh y l π y' v, T.Reach (flagged l₀ false) (flagged l true) ∧
      At θ pre gh y (after emp) l ∧ T.move (flagged l true) true (flagged v true) ∧
      At π pre gh y' (after cell) v ∧ T.Inf (flagged v true) := by
  obtain ⟨θ, bs, gh, y, l, path, src⟩ := occupied_pair
  obtain ⟨π, z, v, first, dst⟩ := switches (.inl rfl) (.inr rfl) src
  refine ⟨θ, bs, gh, y, l, π, z, v, path, src, first, dst, ?_⟩
  refine ⟨(fun s => ∃ w τ a u, (w = emp ∨ w = cell) ∧
    s = flagged u true ∧ At τ bs gh a (after w) u), ⟨cell, π, z, v, .inr rfl, rfl, dst⟩, ?_⟩
  rintro _ ⟨w, τ, a, u, h, rfl, pair⟩
  rcases h with rfl|rfl
  · obtain ⟨τ', a', u', next, ac⟩ := switches (.inl rfl) (.inr rfl) pair
    exact ⟨_, _, .refl _, next, cell, τ', a', u', .inr rfl, rfl, ac⟩
  · obtain ⟨τ', a', u', next, ac⟩ := switches (.inr rfl) (.inl rfl) pair
    exact ⟨_, _, .refl _, next, emp, τ', a', u', .inl rfl, rfl, ac⟩

theorem rounds (n : ℕ) (a : ℕ) : Tree.rounds c n a = c a := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Tree.ret_bind _ _).trans ih

theorem feedback_forbidden :
    ¬ V.move (flagged u₁ false) false (flagged (after emp) false) := by
  intro step
  rcases ((StagePrefix.gate_move_iff (b := false) (acc := false)).mp step).2 with h|h|h
  · cases h
  · exact h
  · have has : pending.out.val 0 = some (.inr 0, emp) := FMap.val_insert_self _ _ _
    have bad : 0 ∈ cleared.out.dom := h _ _ _ has
    rw [noOut] at bad
    exact Finset.notMem_empty _ bad

end
end SSA.Pool.StageOccupied.Example
