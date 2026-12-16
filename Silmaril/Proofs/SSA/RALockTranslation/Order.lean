module

public import Silmaril.SSA.RALockTranslation.Order.Defs

/-! Acquire and release lists with independent order in Neel Krishnaswami's
RA lock machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {P : Set (Heap A)} {Q : Set (X × Heap A)} {s t : Finset A}
  {U : Set (WStore A (Val A))} {V : Set (X × WStore A (Val A))}
  {b : Tree (raLockSig A (Val A) El).R X} (g : Registry A L El)

theorem supports_heldPost (τ : A) (K : Finset L) (ht : Supports (↑t : Set A) Q) :
    Supports (↑(insert τ t ∪ K.image g.key) : Set A) (heldPost g τ Q K) := by
  rw [Finset.coe_union]
  exact supports_starPost (supports_post τ ht) (supports_reserves g K)

omit [Nominal A X] in
theorem heldPost_empty (τ : A) (Q : Set (X × Heap A)) : heldPost g τ Q ∅ = post τ Q := by
  ext ⟨x, w⟩
  exact Set.ext_iff.mp (holding_empty g τ {h | (x, h) ∈ Q}) w

/-- Borrow a list disjoint from the incoming held set. The body may
leave any of these locks held at exit. -/
theorem borrowAll_thread (τ : A) (is : List L) (K : Finset L) (nd : is.Nodup)
    (dis : Disjoint is.toFinset K) (hp : Supports (↑s : Set A) P)
    (hb : (raLockM A (Val A) El).Thread (Registered g) b
      (holding g τ (lent g is P) (is.toFinset ∪ K)) V) :
    (raLockM A (Val A) El).Thread (Registered g) (borrowAll g τ b is) (holding g τ P K) V := by
  induction is generalizing K P s with
  | nil => simpa [borrowAll, lent] using hb
  | cons i is ih =>
    rw [List.toFinset_cons, Finset.disjoint_insert_left] at dis
    have hd : Disjoint is.toFinset (insert i K) := by
      simp [Finset.disjoint_insert_right, (List.nodup_cons.mp nd).1, dis.2]
    rw [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert] at hb
    have sub := ih _ nd.of_cons hd (supports_owned hp (supports_guard (g.inv i))) hb
    obtain ⟨d, hs⟩ := sub.sup
    exact Thread.bind raLockM_equivariant (borrow_thread g i τ K dis.1 hp) (fun _ => sub)
      (fun π hπ _ => hs π hπ)

private theorem return_after (τ : A) (i : L) (K : Finset L) (hi : i ∉ K)
    (ht : Supports (↑t : Set A) Q) (hb : (raLockM A (Val A) El).Thread (Registered g) b U
      (heldPost g τ (starPost Q (guard (g.inv i))) (insert i K))) :
    (raLockM A (Val A) El).Thread (Registered g) (returnAll g τ b [i]) U (heldPost g τ Q K) := by
  let d := returnLock (g.family i) (g.key i) τ
  have ret (x : X) := returnLock_thread g i τ (insert i K) (Finset.mem_insert_self _ _) (supports_slice ht x)
  rw [Finset.erase_insert hi] at ret
  have any := returnLock_thread g i τ (insert i K) (Finset.mem_insert_self _ _)
    (supports_emp (𝔸 := A) (W := Heap A))
  obtain ⟨r, hr⟩ := any.sup
  obtain ⟨s, hs⟩ := hb.sup
  obtain ⟨v, hv⟩ := hb.supQ
  have hq := supports_heldPost g τ K ht
  refine ⟨hb.acts.bind (fun _ => any.acts.bind fun _ => Acts.ret _ _),
    Triple.bind raLockM_equivariant hs hv hq hb.triple ?_, ⟨s ∪ r, ?_⟩, ⟨_, hq⟩⟩
  · intro x
    obtain ⟨u, hu⟩ := (ret x).supQ
    exact Triple.bind raLockM_equivariant hr hu hq (ret x).triple (fun _ => Triple.ret hq (fun _ h => h.1))
  rw [Finset.coe_union]
  refine Tree.supports_bind hs (d := fun x => d.bind fun _ => Tree.ret x) ?_
  intro π hp x
  dsimp only [d]
  rw [Tree.smul_bind, hr π hp]
  simp only [Tree.smul_ret]

/-- Return the listed locks in reverse order, framing the outgoing
held set. The acquisition order is immaterial to this rule. -/
theorem returnAll_thread (τ : A) (js : List L) (K : Finset L) (nd : js.Nodup)
    (dis : Disjoint js.toFinset K) (ht : Supports (↑t : Set A) Q)
    (hb : (raLockM A (Val A) El).Thread (Registered g) b U
      (heldPost g τ (restored g js Q) (js.toFinset ∪ K))) :
    (raLockM A (Val A) El).Thread (Registered g) (returnAll g τ b js) U (heldPost g τ Q K) := by
  induction js generalizing K Q t with
  | nil => simpa [returnAll, restored] using hb
  | cons i js ih =>
    rw [List.toFinset_cons, Finset.disjoint_insert_left] at dis
    have hd : Disjoint js.toFinset (insert i K) := by
      simp [Finset.disjoint_insert_right, (List.nodup_cons.mp nd).1, dis.2]
    rw [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert] at hb
    have hq := supports_starPost ht (supports_guard (g.inv i))
    rw [← Finset.coe_union] at hq
    exact return_after g τ i K dis.1 ht (ih _ nd.of_cons hd hq hb)

end SSA.RALockTranslation.Proofs
