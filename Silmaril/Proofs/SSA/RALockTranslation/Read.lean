module

public import Silmaril.SSA.RALockTranslation.Execution.Thms
public import Silmaril.SSA.RALockTranslation.Limits.Thms

/-! Reflection of heap assertions by Neel Krishnaswami's RA lock
protocol for a read. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {x l τ : A}
  {P : Set (Heap A)} {Q : Set (Val A × Heap A)} {s : Finset A} {F : Fam A Unit (Heap A)}

omit [Infinite A] in
private theorem key_present {w : WStore A (Val A)} {h : Heap A} (hw : w ∈ scA l h.val)
    (hx : x ∈ insert l h.dom) : w.val.val x ≠ none := by
  obtain ⟨V, hv, hl, hc⟩ := hw
  by_cases he : x = l
  · rw [he, hv]
    exact Option.some_ne_none _
  have hk := (h.hdom x).mp ((Finset.mem_insert.mp hx).resolve_left he)
  rcases hc x he with ⟨h₀, _⟩ | ⟨_, _, _, _, h₁, _⟩
  · exact (hk h₀).elim
  rw [h₁]
  exact Option.some_ne_none _

omit [Infinite A] in
/-- Two exact owners can be initialized in one well-formed store iff
the view and history keys fit. Payloads need no disjointness. This
characterizes existence. Particular views must still fit together. -/
theorem compatible_iff (τ l : A) (h k : Heap A) :
    (star (scA τ h.val) (scA l k.val)).Nonempty ↔
      h.val τ = none ∧ k.val l = none ∧ Disjoint (insert τ h.dom) (insert l k.dom) := by
  constructor
  · rintro ⟨w, p, q, hp, hq, hj⟩
    obtain ⟨_, _, h₁, _⟩ := id hp
    obtain ⟨_, _, h₂, _⟩ := id hq
    have hd := (Store.join_iff.mp (show Join p.val q.val w.val from hj)).1
    exact ⟨h₁, h₂, Finset.disjoint_left.mpr fun x hx hy =>
      (hd x).elim (key_present hp hx) (key_present hq hy)⟩
  rintro ⟨ht, hl, hd⟩
  let seed (D : Finset A) (j : Heap A) : WStore A (Val A) := ⟨initial D j, initial_wf D j⟩
  refine ⟨seed ({τ} ∪ {l}) (h.union k), seed {τ} h, seed {l} k, initial_sc τ h ht, initial_sc l k hl, ?_⟩
  exact initial_join {τ} {l} h k (by simpa only [Finset.singleton_union] using hd)

/-- Complete rule for local RA critical reads at fixed keys. Each
compatible input must contain the cell and satisfy the post with
its value and the unchanged private heap. -/
theorem guarded_read_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) Q) :
    (raLockM A (Val A) One).Triple (locked (El := One) (i := ()) (resource l F) l (headRead x) τ)
      (pre τ P) (result Q) ↔
    ∀ h ∈ P, ∀ k ∈ F.sat (), (star (scA τ h.val) (scA l k.val)).Nonempty →
      ∃ v, (h.union k).val x = some v ∧ (v, h) ∈ Q := by
  constructor
  · rintro tr h hh k hk ⟨w, p, q, hp, hq, hj⟩
    have he : p ∈ pre τ P := ⟨h, hh, hp⟩
    cases eq : (h.union k).val x with
    | none =>
      exact ((tr p he emp p (join_emp _)).1 (guarded_read_fault hf hk hp hq hj eq)).elim
    | some v =>
      obtain ⟨n, z, hd, hz, exit⟩ := guarded_read_exit hf hk hp hq hj eq s
      obtain ⟨_, hj', h', hq', he⟩ := tr.exits (supports_result hs) he (join_emp _) exit
        (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd)
      rw [join_func (join_emp _) hj'] at he
      exact ⟨v, rfl, Heap.ext_val (sc_unique he hz) ▸ hq'⟩
  intro all
  refine withLock_fits (El := One) (i := ()) (resource l F) () (resource_determinate l hf)
    (fun _ => Set.Subset.rfl) Set.Subset.rfl hs fun h hh k hk fit => ?_
  obtain ⟨v, hx, hq⟩ := all h hh k hk fit
  obtain ⟨_, _, _, hp, hc, hj⟩ := fit
  have hpost : Supports (↑(s ∪ supp F) : Set A) (starPost Q (F.sat ())) := by
    rw [Finset.coe_union]
    exact supports_starPost hs (fun π hp => F.funSupports π hp ())
  have tr : (heapMachine A).Triple (headRead x) {h.union k} (starPost Q (F.sat ())) := by
    refine LocalAct.triple Heap.w1 (heap_localAct _) hpost ?_
    rintro _ rfl
    refine ⟨by rw [SSA.step_read, hx]; exact Option.some_ne_none _, ?_⟩
    intro O B b z ho hm hb _ _
    obtain ⟨_, rfl, rfl⟩ := SSA.read_mem hx ho hm hb
    exact ⟨h, k, hq, hk, (separate hp hc hj).2⟩
  have hb := body_thread (El := One) l (c := headRead x)
    ⟨Acts.op (by intro he; cases he), tr, ⟨_, supports_headRead x⟩, ⟨_, hpost⟩⟩
  exact ⟨hb.acts, fun w hw => hb.triple w ⟨_, rfl, hw⟩, hb.sup, hb.supQ⟩

/-- The whole source triple for a critical read is equivalent to its
RA translation at all pairs of view keys. No bound on heap domains. -/
theorem guarded_read_all (hf : F.Determinate) (hs : Supports (↑s : Set A) Q) :
    (heapThreads A).Triple (heapSection F (headRead x)) P Q ↔
    ∀ l τ, (raLockM A (Val A) One).Triple
      (locked (El := One) (i := ()) (resource l F) l (headRead x) τ) (pre τ P) (result Q) := by
  refine ⟨fun tr l τ => (translate l τ hf (supports_headRead x) hs
    (Acts.op (by intro e; cases e)) tr).triple, fun tr => ?_⟩
  refine (section_iff hf (supports_headRead x) hs).mpr ?_
  have hq : Supports (↑(s ∪ supp F) : Set A) (starPost Q (F.sat ())) := by
    rw [Finset.coe_union]
    exact supports_starPost hs (fun π hp => F.funSupports π hp ())
  refine LocalAct.triple Heap.w1 (heap_localAct _) hq ?_
  rintro z ⟨h, k, hh, hk, hj⟩
  obtain ⟨hd, rfl⟩ := Heap.join_iff.mp hj
  obtain ⟨l, hl⟩ := Finset.exists_notMem (h.dom ∪ k.dom)
  obtain ⟨τ, ht⟩ := Finset.exists_notMem (insert l (h.dom ∪ k.dom))
  simp only [Finset.mem_union, Finset.mem_insert, not_or] at hl ht
  have fit := (compatible_iff τ l h k).mpr
    ⟨not_ne_iff.mp (mt (h.hdom τ).mpr ht.2.1), not_ne_iff.mp (mt (k.hdom l).mpr hl.2),
      by simp [Ne.symm ht.1, ht.2.2, hl.1, hd]⟩
  obtain ⟨v, hx, hp⟩ := (guarded_read_iff hf hs).mp (tr l τ) h hh k hk fit
  refine ⟨by rw [SSA.step_read, hx]; exact Option.some_ne_none _, ?_⟩
  intro O B b z ho hm hb _ _
  obtain ⟨_, rfl, rfl⟩ := SSA.read_mem hx ho hm hb
  exact ⟨h, k, hp, hk, hj⟩

/-- At distinct keys clear of the head, the RA triple excluding b
holds precisely when a view key prevents allocation of its cell. -/
theorem pointer_ra (x b l τ : A) (hb : b ≠ x) (hl : l ≠ x) (ht : τ ≠ x) (hne : τ ≠ l) :
    (raLockM A (Val A) One).Triple
      (locked (El := One) (i := ()) (resource l (listFam x)) l (headRead x) τ)
      (pre τ {Heap.empty}) (result (exceptName b)) ↔ b = τ ∨ b = l := by
  rw [guarded_read_iff (listFam_determinate x) (supports_exceptName b)]
  have key (a : A) : (star (scA τ (Heap.empty : Heap A).val) (scA l (cell2 x a).val)).Nonempty ↔
      τ ≠ a ∧ l ≠ a := by
    rw [compatible_iff]
    simp [cell2, Heap.empty, Heap.set, Heap.single, ht, hl, hne, and_comm]
  have val (a : A) : ((Heap.empty : Heap A).union (cell2 x a)).val x = some (.name a) := by
    exact cell2_val x a
  constructor
  · intro tr
    by_contra hn
    simp only [not_or] at hn
    obtain ⟨v, hv, hq, _⟩ := tr _ rfl _ ⟨b, hb, rfl⟩ ((key b).mpr ⟨Ne.symm hn.1, Ne.symm hn.2⟩)
    exact hq (Option.some.inj (hv.symm.trans (val b)))
  rintro eq _ rfl _ ⟨a, _, rfl⟩ fit
  obtain ⟨hτ, hl'⟩ := (key a).mp fit
  refine ⟨.name a, val a, fun e => ?_, rfl⟩
  have ha := (Val.name.inj e).symm
  exact eq.elim (fun he => hτ (he.symm.trans ha)) (fun he => hl' (he.symm.trans ha))

end SSA.RALockTranslation.Proofs
