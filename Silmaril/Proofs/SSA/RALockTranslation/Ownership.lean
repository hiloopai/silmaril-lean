module

public import Silmaril.SSA.RALockTranslation.Ownership.Defs

/-! Exact representations of Neel Krishnaswami's heap resources by whole RA histories.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

omit [Infinite A] in
theorem supports_guard (I : HInv A (Val A)) : Supports (↑I.s : Set A) (guard I) := by
  exact supports_set fun π hf h hh => I.smul π hf h.val hh

omit [Infinite A] in
theorem supports_result {Q : Set (X × Heap A)} {s : Finset A} (hq : Supports (↑s : Set A) Q) :
    Supports (↑s : Set A) (result Q) := by
  refine supports_set fun π hf p ⟨h, hh, hw⟩ => ?_
  exact ⟨π • h, hq.smul_mem hf hh, SC.smul π hw⟩

omit [Infinite A] in
theorem supports_pre (l : A) {P : Set (Heap A)} {s : Finset A} (hp : Supports (↑s : Set A) P) :
    Supports (↑(insert l s) : Set A) (pre l P) := by
  refine supports_set fun π hf _ ⟨h, hh, hw⟩ => ?_
  have hc := SC.smul π hw
  rw [hf l (Finset.mem_insert_self _ _)] at hc
  exact ⟨π • h, hp.smul_mem (fun a ha => hf a (Finset.mem_insert_of_mem ha)) hh, hc⟩

/-- Every realizable witness of the pinned invariant is a finite heap. -/
theorem viewLock_sat {Srt : Type} {El : Srt → Type} [∀ s, Nominal A (El s)]
    (I : HInv A (Val A)) (l : A) (s : Srt) (e a : El s) (w : WStore A (Val A)) :
    w ∈ (viewLock I l s e).sat a ↔ a = e ∧ w ∈ pre l (guard I) := by
  constructor
  · rintro ⟨he, σ, hi, hc⟩
    let h : Heap A := ⟨(supp w.val).filter fun x => σ x ≠ none, σ,
      fun x => Finset.mem_filter.trans (and_iff_right_of_imp fun hx => hc.dom hx)⟩
    exact ⟨he, h, hi, hc⟩
  · rintro ⟨he, h, hi, hc⟩
    exact ⟨he, h.val, hi, hc⟩

omit [DecidableEq A] [Infinite A] in
private theorem hist_of_live {p : Store A (Val A)} {l : A} {h : Heap A}
    (hp : SC p l h.val) {x : A} (hx : x ∈ h.dom) :
    ∃ H, p.val x = some (.hist H) := by
  obtain ⟨V, _, hl, hc⟩ := hp
  have hx' := (h.hdom x).mp hx
  rcases hc x (fun e => hx' (e ▸ hl)) with ⟨e, _⟩ | ⟨_, H, _, _, hH, _⟩
  · exact (hx' e).elim
  · exact ⟨H, hH⟩

omit [Infinite A] in
/-- Joined representations have separate heap domains and distinct view keys. -/
theorem separate {p q w : WStore A (Val A)} {τ l : A} {h k : Heap A}
    (hp : p ∈ scA τ h.val) (hq : q ∈ scA l k.val) (hj : Join p q w) :
    τ ≠ l ∧ Join h k (h.union k) := by
  have dis := (Store.join_iff.mp (show Join p.val q.val w.val from hj)).1
  refine ⟨?_, Heap.join_iff.mpr ⟨Finset.disjoint_left.mpr ?_, rfl⟩⟩
  · intro he
    obtain ⟨V, hv, _⟩ := hp
    obtain ⟨U, hu, _⟩ := hq
    subst l
    simpa [hv, hu] using dis τ
  · intro x hx hy
    obtain ⟨H, hH⟩ := hist_of_live hp hx
    obtain ⟨J, hJ⟩ := hist_of_live hq hy
    simpa [hH, hJ] using dis x

omit [Infinite A] in
private theorem complement (h k : Heap A) : ∃ g, Join g h (h.union k) := by
  let g : Heap A := ⟨k.dom \ h.dom, fun a => if a ∈ h.dom then none else k.val a,
    fun a => by by_cases ha : a ∈ h.dom <;> simp [ha, ← k.hdom]⟩
  refine ⟨g, join_comm (Heap.join_iff.mpr ⟨Finset.disjoint_left.mpr
    (fun _ hh hg => (Finset.mem_sdiff.mp hg).2 hh), Heap.ext_val (funext fun x => ?_)⟩)⟩
  change (h.val x).or (k.val x) = (h.val x).or (if x ∈ h.dom then none else k.val x)
  cases e : h.val x <;> simp [h.hdom, e]

omit [Infinite A] in
private theorem common_heap {p q w : Store A (Val A)} {l : A} {h k : Heap A}
    (hp : SC p l h.val) (hq : SC q l k.val)
    (ip : ∀ a c, p.val a = some c → w.val a = some c)
    (iq : ∀ a c, q.val a = some c → w.val a = some c) :
    h.union k = k.union h := by
  obtain ⟨V, hv, hl, hh⟩ := hp
  obtain ⟨U, hu, kl, hk⟩ := hq
  have vu := (ip _ _ hv).symm.trans (iq _ _ hu)
  cases vu
  refine Heap.ext_val (funext fun x => ?_)
  change (h.val x).or (k.val x) = (k.val x).or (h.val x)
  by_cases he : x = l
  · simp [he, hl, kl]
  rcases hh x he with ⟨hn, _⟩ | ⟨v, H, _, heh, hH, _, hm⟩
  · simp [hn]
  rcases hk x he with ⟨kn, _⟩ | ⟨u, J, _, hek, hJ, _, hq⟩
  · simp [kn]
  cases (ip _ _ hH).symm.trans (iq _ _ hJ)
  cases hm.symm.trans hq
  rw [heh, hek]

omit [Infinite A] in
/-- Precision transfers even when the heap footprints vary. The common view
and histories force agreement on every overlapping payload. -/
theorem determinate {l : A} {F : Fam A X (Heap A)} {G : Fam A X (WStore A (Val A))}
    (hl : ∀ a, G.sat a ⊆ pre l (F.sat a)) (hf : F.Determinate) : G.Determinate := by
  intro w b p d q a a' hj hk hp hq
  obtain ⟨h, fh, hc⟩ := hl a hp
  obtain ⟨k, fk, kc⟩ := hl a' hq
  have ip : ∀ x c, p.val.val x = some c → w.val.val x = some c :=
    fun _ _ hw => Store.join_val (join_comm (show Join b.val p.val w.val from hj)) hw
  have iq : ∀ x c, q.val.val x = some c → w.val.val x = some c :=
    fun _ _ hw => Store.join_val (join_comm (show Join d.val q.val w.val from hk)) hw
  obtain ⟨r, hr⟩ := complement h k
  obtain ⟨t, ht⟩ := complement k h
  rw [← common_heap hc kc ip iq] at ht
  obtain ⟨eq, rfl⟩ := hf hr ht fh fk
  obtain rfl := join_cancel (join_comm hr) (join_comm ht)
  have ep : p = q := Subtype.ext (Store.ext_val (funext (SC.val_eq hc kc (fun _ => Iff.rfl) ip iq)))
  subst q
  exact ⟨eq, join_cancel hj hk⟩

end SSA.RALockTranslation.Proofs
