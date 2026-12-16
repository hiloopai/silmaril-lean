module

public import Silmaril.SSA.RALockTranslation.NamedRead.Thms

/-! Completion and replies of allocation followed by a guarded
read on Neel Krishnaswami's named RA machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {l τ x b : A}
  {H : Hist A (Val A)} {U T V : View A} {t : ℕ} {v : Val A}
  {F : Finset Unit} {B : Finset A} {w z : WStore A (Val A)} {y : WStore A (Val A) × Free Unit}

private theorem alloc_fresh (hu : w.val.val τ = some (.view U)) (D : Finset A) :
    ∃ b z, b ∉ D ∧ (raW A (Val A)).Step (Tree.op ⟨.alloc, (τ, .num 1)⟩) w {b} (Tree.ret b) z := by
  let a : (raSig A (Val A)).Act := ⟨.alloc, (τ, .num 1)⟩
  obtain ⟨C, b, z, st⟩ := operation_exists a (sub_step_ne_none.mpr (alloc_ne_none_iff.mpr ⟨U, hu⟩))
  obtain ⟨s, hs, hd⟩ := st.avoids
  obtain ⟨π, fix, fresh⟩ := exists_fresh_perm C (s ∪ supp w) D
    (Finset.disjoint_union_right.mpr ⟨hd, st.disjoint⟩)
  have st' := st.smul raW_equivariant π
  rw [hs π (fun a ha => fix a (Finset.mem_union_left _ ha)), Tree.smul_ret,
    supp_supports w π (fun a ha => fix a (Finset.mem_union_right _ ha))] at st'
  rw [(allocation_store st').1] at fresh st'
  exact ⟨_, _, Finset.disjoint_singleton_left.mp fresh, st'⟩

private theorem alloc_keeps
    (st : (raW A (Val A)).Step (Tree.op ⟨.alloc, (τ, .num 1)⟩) w B (Tree.ret b) z)
    {a : A} {c : Cell A (Val A)} (hc : w.val.val a = some c) : z.val.val a = some c := by
  obtain ⟨_, hn, _, _, _, hz⟩ := allocation_store st
  rw [hz, Store.put_val_ne _ _ (show a ≠ b from fun e => hn (e ▸ Store.mem_supp_of_val hc)), hc]

/-- Prepending the private allocation preserves exactly the
readable payloads of the named critical section. All binders
can avoid any specified finite set. -/
theorem named_allocation_iff (ne : τ ≠ l) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val l = some (.view T)) (hx : w.val.val x = some (.hist H)) (D : Finset A) :
    (∃ B y, Disjoint B D ∧ (lockMachine (cellRegistry l x).locks).Exits
      (reservedAllocateThenTake l τ x) (w, Free.some F) B v y) ↔
    () ∈ F ∧ ∃ t V, (U ⊔ T).ts x ≤ t ∧ H.msg t = some (v, V) := by
  let g := cellRegistry l x
  constructor
  · rintro ⟨_, _, _, run⟩
    unfold reservedAllocateThenTake at run
    rw [allocate_body] at run
    obtain ⟨_, ⟨_, _⟩, _, _, st, rest, _⟩ := named_op_first run
    obtain ⟨rfl, alloc⟩ := (memory_step g _ _ _).mp st
    obtain ⟨hi, _, t, V, le, msg, _⟩ := named_read_store (g := g) (i := ()) ne
      (alloc_keeps alloc hu) (alloc_keeps alloc ht) (alloc_keeps alloc hx) rest
    exact ⟨hi, t, V, le, msg⟩
  rintro ⟨hi, t, V, le, msg⟩
  have plan := Plan.block (g := g) (τ := τ) (retire := true) [()] [()] ∅ ∅
    (by simp) (by simp) (by simp) (by simp) rfl (supports_headRead x) (by simp)
  obtain ⟨K, code⟩ := (plan_target plan).2
  have hs : FunSupports (↑K : Set A) (fun _ : A => reservedBlock g τ [()] [()] (headRead x)) :=
    fun π hπ _ => code π hπ
  obtain ⟨b, p, hd, alloc⟩ := alloc_fresh hu (D ∪ K)
  have step := (memory_step g (F := F) ⟨.alloc, (τ, .num 1)⟩ b (p, Free.some F)).mpr ⟨rfl, alloc⟩
  obtain ⟨n, m, z, _, avoid, _, run⟩ := named_read_message (g := g) (i := ()) ne
    (alloc_keeps alloc hu) (alloc_keeps alloc ht) (alloc_keeps alloc hx) hi le msg (insert b D)
  have ex : (lockMachine g.locks).Exits (body One τ (allocateOne A)) (w, Free.some F) {b} b (p, Free.some F) := by
    rw [allocate_body]
    simpa only [Finset.union_empty] using Exits.step step (.ret _ _)
  obtain ⟨hD, hK⟩ := Finset.disjoint_union_right.mp (Finset.disjoint_singleton_left.mpr hd)
  exact ⟨_, _, Finset.disjoint_union_left.mpr ⟨hD, avoid.mono_right (Finset.subset_insert _ _)⟩,
    Exits.bind hs ex hK run⟩

/-- A well-formed store supplies a message at the merged
timestamp. Under the cell and view premises, existence of a
complete run is equivalent to the free bit being set. -/
theorem named_allocation_completes (ne : τ ≠ l) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val l = some (.view T)) (hx : w.val.val x = some (.hist H)) (D : Finset A) :
    (∃ v B y, Disjoint B D ∧ (lockMachine (cellRegistry l x).locks).Exits
      (reservedAllocateThenTake l τ x) (w, Free.some F) B v y) ↔ () ∈ F := by
  constructor
  · rintro ⟨v, h⟩
    exact ((named_allocation_iff ne hu ht hx D).mp h).1
  intro hf
  have h := merged_message hu ht hx
  obtain ⟨⟨v, V⟩, hv⟩ := Option.ne_none_iff_exists'.mp h
  exact ⟨v, (named_allocation_iff ne hu ht hx D).mpr ⟨hf, _, _, le_rfl, hv⟩⟩

end SSA.RALockTranslation.Proofs
