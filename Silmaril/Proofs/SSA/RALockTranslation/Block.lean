module

public import Silmaril.SSA.RALockTranslation.Block.Defs

/-! Composite lock transfers with independent entry and exit lists.
The heap side uses Neel Krishnaswami's unrestricted take and exhale.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t u : Finset A} (g : Registry A L El)

private theorem takeAll_rule {b : Tree (sourceSig A).R X} (is : List L)
    (ha : Acts (TAct One (heapMachine A)) b) (hs : Supports (↑s : Set A) b)
    (ht : Supports (↑t : Set A) Q) :
    Acts (TAct One (heapMachine A)) (takeAll g b is) ∧
      (∃ v : Finset A, Supports (↑v : Set A) (takeAll g b is)) ∧
      ((heapThreads A).Triple (takeAll g b is) P Q ↔ (heapThreads A).Triple b (lent g is P) Q) := by
  induction is generalizing P with
  | nil => exact ⟨ha, ⟨s, hs⟩, Iff.rfl⟩
  | cons i is ih =>
    obtain ⟨act, ⟨d, sup⟩, eq⟩ := ih (P := star P (guard (g.inv i)))
    let f := heapFamily (g.inv i)
    exact ⟨takeBefore_acts f act, ⟨_, supports_takeBefore f sup⟩, (takeBefore_iff f act sup ht).trans eq⟩

private theorem giveAll_rule {b : Tree (sourceSig A).R X} (js : List L)
    (ha : Acts (TAct One (heapMachine A)) b) (hs : Supports (↑s : Set A) b)
    (ht : Supports (↑t : Set A) Q) :
    Acts (TAct One (heapMachine A)) (giveAll g b js) ∧
      (∃ v : Finset A, Supports (↑v : Set A) (giveAll g b js)) ∧
      ((heapThreads A).Triple (giveAll g b js) P Q ↔ (heapThreads A).Triple b P (restored g js Q)) := by
  induction js generalizing Q t with
  | nil => exact ⟨ha, ⟨s, hs⟩, Iff.rfl⟩
  | cons i js ih =>
    have ht' := supports_starPost ht (supports_guard (g.inv i))
    rw [← Finset.coe_union] at ht'
    obtain ⟨act, ⟨d, sup⟩, eq⟩ := ih ht'
    have hd := heapFamily_determinate (g.inv i)
    exact ⟨release_acts hd act, ⟨_, supports_release _ sup⟩, (release_iff hd act sup ht).trans eq⟩

/-- Finite lists of supported guards require no global registry bound. -/
theorem supports_restored (js : List L) (ht : Supports (↑t : Set A) Q) :
    ∃ r : Finset A, Supports (↑r : Set A) (restored g js Q) := by
  induction js generalizing Q t with
  | nil => exact ⟨t, ht⟩
  | cons i js ih =>
    have ht' := supports_starPost ht (supports_guard (g.inv i))
    rw [← Finset.coe_union] at ht'
    exact ih ht'

/-- The full block remains a supported admissible heap thread. -/
theorem sourceBlock_code (is js : List L) (hs : Supports (↑s : Set A) c) :
    Acts (TAct One (heapMachine A)) (sourceBlock g is js c) ∧
      ∃ v : Finset A, Supports (↑v : Set A) (sourceBlock g is js c) := by
  have he : Supports (↑s : Set A) (embed A (Heap A) One c) :=
    fun π hp => by rw [smul_embed, hs π hp]
  have hq : Supports (↑(∅ : Finset A) : Set A) (∅ : Set (X × Heap A)) :=
    supports_set fun _ _ _ hz => hz.elim
  obtain ⟨act, ⟨_, hd⟩, _⟩ := giveAll_rule (P := ∅) g js (heap_acts c) he hq
  obtain ⟨acts, sup, _⟩ := takeAll_rule (P := ∅) g is act hd hq
  exact ⟨acts, sup⟩

/-- Entry and exit lists can differ even as multisets. No reservation,
support of the precondition or lock-order hypothesis on the heap side. -/
theorem block_iff (is js : List L) (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (sourceBlock g is js c) P Q ↔
      (heapMachine A).Triple c (lent g is P) (restored g js Q) := by
  have he : Supports (↑s : Set A) (embed A (Heap A) One c) :=
    fun π hp => by rw [smul_embed, hs π hp]
  obtain ⟨act, ⟨_, hd⟩, eq⟩ := giveAll_rule (P := lent g is P) g js (heap_acts c) he ht
  obtain ⟨_, hq⟩ := supports_restored g js ht
  exact (takeAll_rule g is act hd ht).2.2.trans (eq.trans (heap_embed_iff hs hq))

omit [Nominal A X] in
private theorem loan_frame (is : List L) (P : Set (Heap A)) (Q : Set (X × Heap A)) (G : Set (Heap A)) :
    star (lent g is P) G = lent g is (star P G) ∧
    starPost (restored g is Q) G = restored g is (starPost Q G) := by
  induction is generalizing P Q with
  | nil => exact ⟨rfl, rfl⟩
  | cons i is ih =>
    obtain ⟨a, b⟩ := ih (star P (guard (g.inv i))) (starPost Q (guard (g.inv i)))
    rw [swap_parts P] at a
    rw [swap_posts Q] at b
    exact ⟨a, b⟩

/-- Compose around an arbitrary registered, key-preserving body.
The incoming and acquired reservations must be the outgoing and
released ones, with no overlap within either union. -/
theorem block_thread [DecidableEq L] (τ : A) (is js : List L) (K H : Finset L)
    (ni : is.Nodup) (nj : js.Nodup) (di : Disjoint is.toFinset K) (dj : Disjoint js.toFinset H)
    (balance : is.toFinset ∪ K = js.toFinset ∪ H)
    (hp : Supports (↑u : Set A) P) (ht : Supports (↑t : Set A) Q)
    {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (Registered g) b (pre τ (lent g is P)) (post τ (restored g js Q))) :
    (raLockM A (Val A) El).Thread (Registered g) (borrowAll g τ (returnAll g τ b js) is)
      (holding g τ P K) (heldPost g τ Q H) := by
  refine borrowAll_thread g τ is K ni di hp ?_
  rw [balance]
  exact returnAll_thread g τ js H nj dj ht (reserve_frame g τ (js.toFinset ∪ H) hb)

/-- Transport a whole §8.7 block with independent lock lists, preserving
the caller's key and exactly the live heap. -/
theorem block_exact [DecidableEq L] (τ : A) (is js : List L) (K H : Finset L)
    (ni : is.Nodup) (nj : js.Nodup) (di : Disjoint is.toFinset K) (dj : Disjoint js.toFinset H)
    (balance : is.toFinset ∪ K = js.toFinset ∪ H)
    (hs : Supports (↑s : Set A) c) (hp : Supports (↑u : Set A) P) (ht : Supports (↑t : Set A) Q)
    (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapThreads A).Triple (sourceBlock g is js c) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (reservedBlock g τ is js c)
      (holding g τ P K) (heldPost g τ Q H) := by
  have h := body_thread (El := El) τ ⟨ha, (block_iff g is js hs ht).mp tr,
    ⟨_, hs⟩, supports_restored g js ht⟩
  exact block_thread g τ is js K H ni nj di dj balance hp ht
    ⟨body_acts g τ c, h.triple, h.sup, h.supQ⟩

/-- Free is allowed when all retired histories accompany the caller.
Every returned lock still satisfies its exact registered invariant. -/
theorem block_retired [DecidableEq L] (τ : A) (is js : List L) (K H : Finset L)
    (ni : is.Nodup) (nj : js.Nodup) (di : Disjoint is.toFinset K) (dj : Disjoint js.toFinset H)
    (balance : is.toFinset ∪ K = js.toFinset ∪ H)
    (hs : Supports (↑s : Set A) c) (hp : Supports (↑u : Set A) P) (ht : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple (sourceBlock g is js c) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (reservedBlock g τ is js c)
      (holding g τ (star P (zeros A)) K) (heldPost g τ (starPost Q (zeros A)) H) := by
  obtain ⟨_, hq⟩ := supports_restored g js ht
  have h := retired_body (El := El) τ hs hq ((block_iff g is js hs ht).mp tr)
  rw [(loan_frame g is P Q _).1, (loan_frame g js P Q _).2] at h
  exact block_thread g τ is js K H ni nj di dj balance (supports_owned hp supports_zeros)
    (supports_retired ht) ⟨body_acts g τ c, h.triple, h.sup, h.supQ⟩

end SSA.RALockTranslation.Proofs
