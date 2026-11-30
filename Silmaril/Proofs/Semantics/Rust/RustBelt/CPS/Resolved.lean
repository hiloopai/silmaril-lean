module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Operational (InRange Literal Location LockState)

private theorem literalView_ofResolved (heap : Operational.Heap) :
    (Heap.ofResolved heap).literalView = heap := by
  funext l
  unfold Heap.ofResolved Heap.literalView
  cases h : heap l with
  | none => simp [h]
  | some cell => cases cell; simp [h]

private theorem ofResolved_none {heap : Operational.Heap} {l : Location} :
    (Heap.ofResolved heap) l = none ↔ heap l = none := by
  unfold Heap.ofResolved
  cases heap l <;> simp

private theorem ofResolved_isSome (heap : Operational.Heap) (l : Location) :
    ((Heap.ofResolved heap) l).isSome = (heap l).isSome := by
  unfold Heap.ofResolved
  cases heap l <;> rfl

private theorem ofResolved_some {heap : Operational.Heap} {l : Location}
    {lock : LockState} {literal : Literal} :
    (Heap.ofResolved heap) l = some ⟨lock, .lit literal⟩ ↔ heap l = some ⟨lock, literal⟩ := by
  unfold Heap.ofResolved
  cases heap l with
  | none => simp
  | some cell => cases cell; simp

private theorem ofResolved_lookup {heap : Operational.Heap} {l : Location}
    {lock : LockState} {v : Value} (h : (Heap.ofResolved heap) l = some ⟨lock, v⟩) :
    ∃ literal, heap l = some ⟨lock, literal⟩ ∧ v = .lit literal := by
  unfold Heap.ofResolved at h
  cases lookup : heap l with
  | none => simp [lookup] at h
  | some cell =>
    cases cell
    simp only [lookup, Option.map_some, Option.some.injEq, Cell.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩

private theorem ofResolved_set (heap : Operational.Heap) (l : Location) (cell : Operational.Cell) :
    Heap.ofResolved (heap.set l cell) =
      (Heap.ofResolved heap).set l ⟨cell.lock, .lit cell.value⟩ := by
  funext p
  by_cases eq : p = l <;> simp [Operational.Heap.set, Heap.set, Heap.ofResolved, eq]

private theorem ofResolved_initMem (heap : Operational.Heap) (l : Location) (size : Int) :
    Heap.ofResolved (heap.initMem l size) = (Heap.ofResolved heap).initMem l size := by
  funext p
  by_cases range : InRange l size p <;>
    simp [Operational.Heap.initMem, Heap.initMem, Heap.ofResolved, range]

private theorem ofResolved_freeMem (heap : Operational.Heap) (l : Location) (size : Int) :
    Heap.ofResolved (heap.freeMem l size) = (Heap.ofResolved heap).freeMem l size := by
  funext p
  by_cases range : InRange l size p <;>
    simp [Operational.Heap.freeMem, Heap.freeMem, Heap.ofResolved, range]

private theorem embed_step {e r : Operational.Expr} {heap next : Operational.Heap}
    {children : List Operational.Expr} (h : Operational.HeadStep e heap r next children) :
    HeadStep (ofResolved e) (Heap.ofResolved heap) (ofResolved r) (Heap.ofResolved next)
      (children.map ofResolved) := by
  cases h
  case readSc lookup => exact .readSc (ofResolved_some.mpr lookup)
  case readNa1 lookup => rw [ofResolved_set]; exact .readNa1 (ofResolved_some.mpr lookup)
  case readNa2 lookup => rw [ofResolved_set]; exact .readNa2 (ofResolved_some.mpr lookup)
  case writeSc lookup => rw [ofResolved_set]; exact .writeSc rfl (ofResolved_some.mpr lookup)
  case writeNa1 lookup => rw [ofResolved_set]; exact .writeNa1 rfl (ofResolved_some.mpr lookup)
  case writeNa2 lookup => rw [ofResolved_set]; exact .writeNa2 rfl (ofResolved_some.mpr lookup)
  case casFail ne lookup => exact .casFail rfl rfl (ofResolved_some.mpr lookup) ne
  case casSuc lookup eq =>
    rw [ofResolved_set]
    exact .casSuc rfl rfl (ofResolved_some.mpr lookup) (by simpa only [LitEq, literalView_ofResolved] using eq)
  case casStuck readers lookup eq =>
    exact .casStuck rfl rfl (ofResolved_some.mpr lookup) readers
      (by simpa only [LitEq, literalView_ofResolved] using eq)
  case alloc size fresh =>
    rw [ofResolved_initMem]
    exact .alloc size (fun i => ofResolved_none.mpr (fresh i))
  case free size live =>
    rw [ofResolved_freeMem]
    exact .free size (by simpa only [ofResolved_isSome] using live)
  case fork => exact .fork

theorem resolved_headStep_iff {e : Operational.Expr} {heap : Operational.Heap}
    {result : Expr} {next : Heap} {children : List Expr} :
    HeadStep (ofResolved e) (Heap.ofResolved heap) result next children ↔
      ∃ r h cs, Operational.HeadStep e heap r h cs ∧
        result = ofResolved r ∧ next = Heap.ofResolved h ∧ children = cs.map ofResolved := by
  constructor
  · intro step
    cases e <;> simp only [ofResolved, Expr.stuck] at step <;> cases step
    case read.readSc lookup =>
      obtain ⟨_, lookupLit, rfl⟩ := ofResolved_lookup lookup
      exact ⟨_, _, _, .readSc lookupLit, rfl, rfl, rfl⟩
    case read.readNa1 lookup =>
      obtain ⟨_, lookupLit, rfl⟩ := ofResolved_lookup lookup
      exact ⟨_, _, _, .readNa1 lookupLit, rfl, by rw [ofResolved_set], rfl⟩
    case read.readNa2 lookup =>
      obtain ⟨_, lookupLit, rfl⟩ := ofResolved_lookup lookup
      exact ⟨_, _, _, .readNa2 lookupLit, rfl, by rw [ofResolved_set], rfl⟩
    case write.writeSc value lookup =>
      obtain ⟨_, lookupLit, rfl⟩ := ofResolved_lookup lookup
      cases value
      exact ⟨_, _, _, .writeSc lookupLit, rfl, by rw [ofResolved_set], rfl⟩
    case write.writeNa1 value lookup =>
      obtain ⟨_, lookupLit, rfl⟩ := ofResolved_lookup lookup
      cases value
      exact ⟨_, _, _, .writeNa1 lookupLit, rfl, by rw [ofResolved_set], rfl⟩
    case write.writeNa2 value lookup =>
      obtain ⟨_, lookupLit, rfl⟩ := ofResolved_lookup lookup
      cases value
      exact ⟨_, _, _, .writeNa2 lookupLit, rfl, by rw [ofResolved_set], rfl⟩
    case cas.casFail =>
      simp only [Expr.toValue, Option.some.injEq, Value.lit.injEq] at *
      subst_vars
      exact ⟨_, _, _, .casFail (ofResolved_some.mp (by assumption)) (by assumption), rfl, rfl, rfl⟩
    case cas.casSuc =>
      simp only [Expr.toValue, Option.some.injEq, Value.lit.injEq, LitEq, literalView_ofResolved] at *
      subst_vars
      exact ⟨_, _, _, .casSuc (ofResolved_some.mp (by assumption)) (by assumption), rfl,
        by rw [ofResolved_set], rfl⟩
    case cas.casStuck =>
      simp only [Expr.toValue, Option.some.injEq, Value.lit.injEq, LitEq, literalView_ofResolved] at *
      subst_vars
      exact ⟨_, _, _, .casStuck (ofResolved_some.mp (by assumption)) (by assumption)
        (by assumption), rfl, rfl, rfl⟩
    case alloc.alloc size fresh =>
      exact ⟨_, _, _, .alloc size (fun i => ofResolved_none.mp (fresh i)), rfl,
        (ofResolved_initMem ..).symm, rfl⟩
    case free.free size live =>
      exact ⟨_, _, _, .free size (by simpa only [ofResolved_isSome] using live), rfl,
        (ofResolved_freeMem ..).symm, rfl⟩
    case fork.fork => exact ⟨_, _, _, .fork, rfl, rfl, rfl⟩
    all_goals
      rename_i h
      cases h
  · rintro ⟨r, h, cs, step, rfl, rfl, rfl⟩
    exact embed_step step

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS
