module

public import Silmaril.SSA.RALockTranslation.Stack.Defs

/-! Finite nested critical sections for Neel Krishnaswami's local
heap and RA thread machines, §§8.7, 9.4(d), 11.4. See
NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A} (g : Registry A L El)

private theorem stack_source (is : List L) (hs : Supports (↑s : Set A) c) :
    Acts (TAct One (heapMachine A)) (sourceStack g c is) ∧
      ∃ d : Finset A, Supports (↑d : Set A) (sourceStack g c is) := by
  induction is with
  | nil => exact ⟨heap_acts c, s, fun π hp => by rw [sourceStack, smul_embed, hs π hp]⟩
  | cons i is ih =>
    obtain ⟨ha, _, hd⟩ := ih
    exact ⟨bracket_acts (heapFamily_determinate _) ha, _, supports_bracket hd⟩

private theorem added_support (i : L) (ht : Supports (↑t : Set A) Q) :
    Supports (↑(t ∪ (g.inv i).s) : Set A) (starPost Q (guard (g.inv i))) := by
  rw [Finset.coe_union]
  exact supports_starPost ht (supports_guard _)

/-- Characterize a whole nested §8.7 triple by one separated heap
contract. No restriction on the ordinary heap operations. -/
theorem stack_iff (is : List L) (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (sourceStack g c is) P Q ↔
      (heapMachine A).Triple c (lent g is P) (restored g is Q) := by
  induction is generalizing P Q t with
  | nil => exact heap_embed_iff hs ht
  | cons i is ih =>
    obtain ⟨ha, _, hd⟩ := stack_source g is hs
    exact (bracket_iff (heapFamily_determinate _) ha hd ht).trans (ih (added_support g i ht))

/-- Compile a whole nested source triple, retaining the caller's
original key. Exact private ownership excludes free. -/
theorem stack_exact (is : List L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapThreads A).Triple (sourceStack g c is) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (stack g c is τ) (pre τ P) (post τ Q) := by
  induction is generalizing τ P Q t with
  | nil =>
    have h := body_thread (El := El) τ ⟨ha, (heap_embed_iff hs ht).mp tr, ⟨_, hs⟩, ⟨_, ht⟩⟩
    exact ⟨body_acts g τ c, h.triple, h.sup, h.supQ⟩
  | cons i is ih =>
    obtain ⟨act, _, hd⟩ := stack_source g is hs
    have hb := (bracket_iff (heapFamily_determinate _) act hd ht).mp tr
    exact nested_registered g i τ ht (ih (g.key i) (added_support g i ht) hb)

/-- Arbitrary heap operations under finitely many nested locks.
Only the private heap acquires retired histories. -/
theorem stack_retired (is : List L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (tr : (heapThreads A).Triple (sourceStack g c is) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (stack g c is τ)
      (pre τ (star P (zeros A))) (post τ (starPost Q (zeros A))) := by
  induction is generalizing τ P Q t with
  | nil =>
    have h := retired_body (El := El) τ hs ht ((heap_embed_iff hs ht).mp tr)
    exact ⟨body_acts g τ c, h.triple, h.sup, h.supQ⟩
  | cons i is ih =>
    obtain ⟨act, _, hd⟩ := stack_source g is hs
    have hb := (bracket_iff (heapFamily_determinate _) act hd ht).mp tr
    have sub := ih (g.key i) (added_support g i ht) hb
    erw [swap_parts P (guard (g.inv i)), swap_posts Q (guard (g.inv i))] at sub
    exact nested_registered g i τ (supports_retired ht) sub

/-- The fresh outer key and result fit the sequence, loop and parallel rules. -/
theorem enter_exact (i : L) (is : List L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapThreads A).Triple (sourceStack g c (i :: is)) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (enterStack g c i is τ) (pre τ P) (result Q) := by
  obtain ⟨act, _, hd⟩ := stack_source g is hs
  have hb := (bracket_iff (heapFamily_determinate _) act hd ht).mp tr
  exact withLock_registered g i τ ht (stack_exact g is (g.key i) hs (added_support g i ht) ha hb)

/-- The same outer interface for the translation allowing free. -/
theorem enter_retired (i : L) (is : List L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (tr : (heapThreads A).Triple (sourceStack g c (i :: is)) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (enterStack g c i is τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) := by
  obtain ⟨act, _, hd⟩ := stack_source g is hs
  have hb := (bracket_iff (heapFamily_determinate _) act hd ht).mp tr
  have sub := stack_retired g is (g.key i) hs (added_support g i ht) hb
  erw [swap_parts P (guard (g.inv i)), swap_posts Q (guard (g.inv i))] at sub
  exact withLock_registered g i τ (supports_retired ht) sub

end SSA.RALockTranslation.Proofs
