module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Dominance.Defs
public import Silmaril.Semantics.CallDominance.Thms
import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms
import Silmaril.Semantics.FunctionBag.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCallDominance

open Silmaril.Elf.Corpus.SqliteJulianDay.Bag
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Dominance
open Silmaril.Semantics.CallDominance
open Silmaril.Semantics.FunctionBag
open Silmaril.X86.MemEvent (Event)

variable {slot : Nat} {tailEffects : List Event}

theorem wire_iff {src : FunctionId} {site : Nat} {dst : FunctionId} :
    (link slot tailEffects).flatten.Allows src (.internal site dst) ↔
      src = caller ∧ site = callSite ∧ dst = leaf := by
  change (⟨src, site, dst⟩ : Wire) ∈ (link slot tailEffects).flatten.wires ↔ _
  rw [(flattened slot tailEffects).2.2.1]
  simp

theorem internal_iff {src dst : FunctionId} :
    internalCall slot tailEffects src dst ↔ src = caller ∧ dst = leaf := by
  constructor
  · rintro ⟨_, _, site, wire⟩
    obtain ⟨srcEq, _, dstEq⟩ := wire_iff.mp wire
    exact ⟨srcEq, dstEq⟩
  · rintro ⟨rfl, rfl⟩
    have wire := (wire_iff (slot := slot) (tailEffects := tailEffects)).mpr ⟨rfl, rfl, rfl⟩
    have valid := (link slot tailEffects).flatten_valid (siblings_valid slot tailEffects)
    obtain ⟨srcMem, dstMem⟩ := valid.2.2.2.1 ⟨caller, callSite, leaf⟩ wire
    exact ⟨srcMem, dstMem, callSite, wire⟩

private theorem caller_ne_leaf : caller ≠ leaf := by decide

private theorem edge_iff {src dst : Option FunctionId} :
    edge slot tailEffects src dst ↔
      (src = none ∧ dst = some caller) ∨ (src = some caller ∧ dst = some leaf) := by
  cases src <;> cases dst <;> simp [edge, withRoot, internal_iff]

private theorem parent_iff {ancestor child : Option FunctionId} :
    parent child = some ancestor ↔
      (ancestor = none ∧ child = some caller) ∨ (ancestor = some caller ∧ child = some leaf) := by
  cases child with
  | none => simp [parent]
  | some f =>
    by_cases hc : f = caller
    · subst f
      simp [parent, Ne.symm caller_ne_leaf, eq_comm]
    · by_cases hl : f = leaf
      · subst f
        simp [parent, hc, eq_comm]
      · simp [parent, hc, hl]

private theorem ancestor_iff {ancestor child : Option FunctionId} :
    Ancestor parent ancestor child ↔
      (ancestor = none ∧ (child = some caller ∨ child = some leaf)) ∨
      (ancestor = some caller ∧ child = some leaf) := by
  constructor
  · intro ancestry
    induction ancestry with
    | single step =>
      have := parent_iff.mp step
      grind
    | tail _ step ih =>
      have := parent_iff.mp step
      grind [caller_ne_leaf]
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact .single (parent_iff.mpr (.inl ⟨rfl, rfl⟩))
    · exact .tail (.single (parent_iff.mpr (.inl ⟨rfl, rfl⟩)))
        (parent_iff.mpr (.inr ⟨rfl, rfl⟩))
    · exact .single (parent_iff.mpr (.inr ⟨rfl, rfl⟩))

private theorem path_cases {target : Option FunctionId} {vertices : List (Option FunctionId)}
    (path : Path (edge slot tailEffects) target none vertices) :
    (target = none ∧ vertices = [none]) ∨
      (target = some caller ∧ vertices = [none, some caller]) ∨
      (target = some leaf ∧ vertices = [none, some caller, some leaf]) := by
  cases path with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons _ next _ entry tail =>
    have : next = some caller := by simpa using edge_iff.mp entry
    subst next
    cases tail with
    | nil => exact .inr (.inl ⟨rfl, rfl⟩)
    | @cons _ next _ call tail =>
      have : next = some leaf := by simpa using edge_iff.mp call
      subst next
      cases tail with
      | nil => exact .inr (.inr ⟨rfl, rfl⟩)
      | cons step _ =>
        exfalso
        simpa [caller_ne_leaf, Ne.symm caller_ne_leaf] using edge_iff.mp step

theorem tree (slot : Nat) (tailEffects : List Event) :
    DominatorTree (edge slot tailEffects) none parent := by
  have entry : edge slot tailEffects none (some caller) := edge_iff.mpr (.inl ⟨rfl, rfl⟩)
  have call : edge slot tailEffects (some caller) (some leaf) := edge_iff.mpr (.inr ⟨rfl, rfl⟩)
  have liveLeaf : Reachable (edge slot tailEffects) none (some leaf) :=
    .tail (.single entry) call
  intro ancestor child
  rw [ancestor_iff]
  constructor
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨.single entry, fun _ path => path.source_mem⟩, by simp⟩
    · exact ⟨⟨liveLeaf, fun _ path => path.source_mem⟩, by simp⟩
    · refine ⟨⟨liveLeaf, ?_⟩, by simp [caller_ne_leaf]⟩
      intro vertices path
      rcases path_cases path with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · cases h
      · simp [Ne.symm caller_ne_leaf] at h
      · simp
  · rintro ⟨⟨live, visits⟩, strict⟩
    obtain ⟨vertices, path⟩ := reachable_iff_path.mp live
    have seen := visits vertices path
    rcases path_cases path with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (strict (List.mem_singleton.mp seen)).elim
    · exact .inl ⟨by simpa [strict] using seen, .inl rfl⟩
    · have : ancestor = none ∨ ancestor = some caller := by simpa [strict] using seen
      exact this.elim (fun h => .inl ⟨h, .inr rfl⟩) (fun h => .inr ⟨h, rfl⟩)

theorem leaf_bypass (slot : Nat) (tailEffects : List Event) :
    Bypasses (edgeWithExports slot tailEffects) none (some caller) (some leaf) := by
  have retained : leafExport slot ∈ (link slot tailEffects).flatten.exports := by
    rw [(flattened slot tailEffects).2.1]
    exact .head _
  have entry : edgeWithExports slot tailEffects none (some leaf) :=
    .inr ⟨leafExport slot, retained, rfl, rfl⟩
  exact ⟨[none, some leaf], .cons entry .nil, by simp [caller_ne_leaf]⟩

end Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCallDominance
