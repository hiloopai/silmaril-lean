module

public import Silmaril.Jitawa.Heap.Defs
import Silmaril.Proofs.Jitawa.Heap.Arena

/-!
# Proofs: copying compaction

Proofs for the compaction part of `Silmaril.Jitawa.Heap.Thms`: a `GcCompaction` of a
well-formed arena is well-formed, forwards every node to one with the same denotation, and
keeps sharing. Nothing imports this module except that header.
-/

public section

namespace Silmaril.Proofs.Jitawa.Heap

open Silmaril.Jitawa.Heap

variable {D : Type}

theorem fwdNode_cons {fwd : FwdMap} {x y : NodeId} {n' : SyntaxNode}
    (h : FwdNode fwd (.cons x y) n') :
    ∃ x' y', n' = .cons x' y' ∧ fwd x = some x' ∧ fwd y = some y' := by
  cases n' <;> simp only [FwdNode] at h
  exact ⟨_, _, rfl, h⟩

theorem fwd_injective {src dst : DenseArena D} {roots : List NodeId} {fwd : FwdMap}
    (hc : GcCompaction src dst roots fwd) {i i' j : NodeId} (h : fwd i = some j)
    (h' : fwd i' = some j) : i = i' := by
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd (hc.mono i i' j j h h' hlt) (Nat.lt_irrefl j)
  · exact heq
  · exact absurd (hc.mono i' i j j h' h hgt) (Nat.lt_irrefl j)

theorem gcCompact_preserves_wf {src dst : DenseArena D} {roots : List NodeId} {fwd : FwdMap}
    (hsrc : src.WellFormed) (hc : GcCompaction src dst roots fwd) : dst.WellFormed := by
  intro j n' hj
  obtain ⟨i, hi⟩ := hc.compact j (lt_of_getElem? hj)
  obtain ⟨n, n'', hn, hn'', hf⟩ := hc.copy i j hi
  rw [hj] at hn''; cases hn''
  have hok := hsrc i n hn
  cases n with
  | cons x y =>
    obtain ⟨x', y', rfl, hx, hy⟩ := fwdNode_cons hf
    exact ⟨hc.mono x i x' j hx hi hok.1, hc.mono y i y' j hy hi hok.2⟩
  | _ =>
    simp only [FwdNode] at hf
    subst hf
    simp only [DenseArena.NodeOk, hc.syms, hc.ints, hc.strs, hc.imports] at hok ⊢ <;> exact hok

theorem gcCompact_preserves_denotation {src dst : DenseArena D} {roots : List NodeId}
    {fwd : FwdMap} (hsrc : src.WellFormed) (hc : GcCompaction src dst roots fwd)
    (res : D → Option (SExp D)) {i j : NodeId} (hij : fwd i = some j) :
    dst.decodeWith res j = src.decodeWith res i := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    obtain ⟨n, n', hn, hn', hf⟩ := hc.copy i j hij
    have hok := hsrc i n hn
    cases n with
    | cons x y =>
      obtain ⟨x', y', rfl, hx, hy⟩ := fwdNode_cons hf
      rw [decodeWith_cons_eq hn hok.1 hok.2,
        decodeWith_cons_eq hn' (hc.mono x i x' j hx hij hok.1) (hc.mono y i y' j hy hij hok.2),
        ih x hok.1 hx, ih y hok.2 hy]
    | _ =>
      simp only [FwdNode] at hf
      subst hf
      rw [DenseArena.decodeWith, DenseArena.decodeWith, hn, hn']
      all_goals simp only [hc.syms, hc.ints, hc.strs, hc.imports]

theorem gcCompact_roots_denote {src dst : DenseArena D} {roots : List NodeId} {fwd : FwdMap}
    (hsrc : src.WellFormed) (hc : GcCompaction src dst roots fwd) (res : D → Option (SExp D))
    {r : NodeId} (hr : r ∈ roots) :
    ∃ j, fwd r = some j ∧ dst.decodeWith res j = src.decodeWith res r := by
  have hs := (hc.dom r).mpr (.root hr)
  cases hfr : fwd r with
  | none => rw [hfr] at hs; cases hs
  | some j => exact ⟨j, rfl, gcCompact_preserves_denotation hsrc hc res hfr⟩

theorem gcCompact_preserves_sharing {src dst : DenseArena D} {roots : List NodeId}
    {fwd : FwdMap} (hc : GcCompaction src dst roots fwd) :
    (∀ p q c p' q', src.Child p c → src.Child q c → fwd p = some p' → fwd q = some q' →
      ∃ c', fwd c = some c' ∧ dst.Child p' c' ∧ dst.Child q' c') ∧
    (∀ i i' j, fwd i = some j → fwd i' = some j → i = i') := by
  refine ⟨?_, fun _ _ _ h h' => fwd_injective hc h h'⟩
  have step : ∀ p c p', src.Child p c → fwd p = some p' →
      ∃ c', fwd c = some c' ∧ dst.Child p' c' := by
    intro p c p' ⟨x, y, hp, hcxy⟩ hfp
    obtain ⟨n, n', hn, hn', hf⟩ := hc.copy p p' hfp
    rw [hp] at hn; cases hn
    obtain ⟨x', y', rfl, hx, hy⟩ := fwdNode_cons hf
    rcases hcxy with rfl | rfl
    · exact ⟨x', hx, x', y', hn', .inl rfl⟩
    · exact ⟨y', hy, x', y', hn', .inr rfl⟩
  intro p q c p' q' hp hq hfp hfq
  obtain ⟨c₁, hc₁, hpc⟩ := step p c p' hp hfp
  obtain ⟨c₂, hc₂, hqc⟩ := step q c q' hq hfq
  rw [hc₁] at hc₂; cases hc₂
  exact ⟨c₁, hc₁, hpc, hqc⟩

/-- Nodes reachable in a well-formed arena are nodes of it. -/
theorem reachable_lt {a : DenseArena D} (ha : a.WellFormed) {roots : List NodeId}
    (hroots : ∀ r ∈ roots, r < a.nodes.length) {i : NodeId} (h : Reachable a roots i) :
    i < a.nodes.length := by
  induction h with
  | root hr => exact hroots _ hr
  | child _ hpc ih =>
    obtain ⟨x, y, hp, hcxy⟩ := hpc
    have hok := ha _ _ hp
    rcases hcxy with rfl | rfl
    · exact Nat.lt_trans hok.1 ih
    · exact Nat.lt_trans hok.2 ih

/-- The identity is a compaction of a well-formed arena from all of its nodes. -/
theorem gcCompaction_id {a : DenseArena D} (ha : a.WellFormed) :
    GcCompaction a a (List.range a.nodes.length)
      (fun i => if i < a.nodes.length then some i else none) where
  syms := rfl
  ints := rfl
  strs := rfl
  imports := rfl
  dom i := by
    constructor
    · intro h
      by_cases hi : i < a.nodes.length
      · exact .root (List.mem_range.mpr hi)
      · simp [hi] at h
    · intro h
      have := reachable_lt ha (fun r hr => List.mem_range.mp hr) h
      simp [this]
  copy i j h := by
    by_cases hi : i < a.nodes.length
    · simp only [hi, ite_true, Option.some.injEq] at h
      subst h
      refine ⟨a.nodes[i], a.nodes[i], List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hi, ?_⟩
      have hok := ha i a.nodes[i] (List.getElem?_eq_getElem hi)
      generalize a.nodes[i] = n at hok
      cases n with
      | cons x y =>
        exact ⟨by simp [Nat.lt_trans hok.1 hi], by simp [Nat.lt_trans hok.2 hi]⟩
      | _ => rfl
    · simp [hi] at h
  mono i i' j j' h h' hlt := by
    by_cases hi : i < a.nodes.length <;> by_cases hi' : i' < a.nodes.length <;>
      simp [hi, hi'] at h h'
    subst h; subst h'; exact hlt
  compact j hj := ⟨j, by simp [hj]⟩

end Silmaril.Proofs.Jitawa.Heap
