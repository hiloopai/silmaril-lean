module

import Silmaril.SSA.StageOccupied.Thms
import all tests.ssa.«stage-occupied».Matched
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

open SSA.Vcf4d4394.SC.Pool (RawChain slotOwn)
open SSA.V15c66f83.SC.Pool (cfg0_slots)
variable (φ : Std.Fml ℕ)
abbrev bank : C Y := (cfg0 S Y).withTbl (Tbl.nil.lkIns 3 (φ, .free (piece cell)))
abbrev ended := (bank φ).withTbl ((bank φ).toTbl.lkDel 3)
abbrev key : R := SSA.cell (Heap ℕ) 3 (LCell.full false φ)

theorem takeCell : Move Std.Fml.sem (bank φ) (key φ) (.node (.destroy 3 (piece cell))) (ended φ) (piece cell) :=
  .node (.node trivial (.destroy _ _ _ (join_comm (join_emp _)) (FMap.val_insert_self _ _ _)
    (join_comm (join_emp _)))) (Finset.disjoint_empty_left _)

theorem stocked : stock (bank φ) = {.lock 3} := by
  unfold stock bank
  change ((cfg0 S Y : C Y).withTbl ((cfg0 S Y : C Y).toTbl.lkIns _ _)).slots.filter _ = _
  rw [Cfg.slots_lkIns, cfg0_slots]
  simp only [Finset.filter_insert, Finset.filter_singleton,
    show slotOwn (Slot.lock 3) = false from rfl, show slotOwn (Slot.rest : Slot ℕ) = true from rfl,
    show slotOwn (Slot.env : Slot ℕ) = true from rfl, Bool.true_eq_false, ↓reduceIte, Finset.insert_empty]

abbrev other : Heap ℕ := (emp : Heap ℕ).set 1 (.num 0)

theorem accepts : Compatible (bank φ) other := by
  have val : (bank φ).lk.val 3 = some (φ, .free (piece cell)) := FMap.val_insert_self _ _ _
  refine ⟨cell, Heap.union other cell, ?_, Heap.join_iff.mpr ⟨?_, rfl⟩⟩
  · rw [stocked, BigJoin.singleton_iff, Cfg.part_lock_of val]; rfl
  · change Disjoint ({1} : Finset ℕ) {0}
    simp

theorem transported : ∃ h, RawChain Std.Fml.sem (bank φ) (other, (key φ).2) (ended φ) (h, (piece cell).2) :=
  let chain : RawChain Std.Fml.sem (bank φ) (key φ) (ended φ) (piece cell) :=
    .cons (l := .node (.destroy 3 (piece cell))) trivial (takeCell φ) .nil
  let ⟨h, path, _⟩ := replay chain (accepts φ)
  ⟨h, path⟩

/-- The key alone cannot authorize a destroy into an overlapping heap. -/
theorem overlap (σ' : C Y) (p : R) :
    ¬ Move Std.Fml.sem (bank φ) (cell, (key φ).2) (.node (.destroy 3 (piece cell))) σ' p := by
  intro mv
  cases mv with | node act _ =>
  cases act with | node _ t =>
  cases t with | destroy _ _ _ tk _ got =>
  have same := join_func tk.1 (join_emp _)
  have j := got.1
  rw [← same] at j
  have mem : 0 ∈ cell.dom := Finset.mem_singleton_self _
  exact Finset.disjoint_left.mp (Heap.join_iff.mp j).1 mem mem

theorem incompatible : ¬ Compatible (bank φ) cell := by
  intro h
  obtain ⟨w, edge, _⟩ := retake (l := .node (.destroy 3 (piece cell))) trivial (takeCell φ) h
  exact overlap φ _ _ edge

theorem visible : ¬ LocalTarget (1 : FinPerm ℕ) (bank φ)
    (.node (.destroy 3 (piece cell)) : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Y) := by
  intro localKey
  have no := localKey.1 _ _ (.inr (.inr rfl))
  have live : (bank φ).lk.val 3 = some (φ, .free (piece cell)) := FMap.val_insert_self _ _ _
  change (bank φ).lk.val 3 = none at no
  rw [live] at no
  cases no

theorem creation : ¬ NoCreate (Tree.node ⟨.inr .newlock, φ⟩ (fun _ => ⊥) : Code Y) :=
  fun h => h.unfold.2.1 rfl

end
end SSA.Pool.StageOccupied.Example
