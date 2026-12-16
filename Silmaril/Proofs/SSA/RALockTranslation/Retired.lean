module

public import Silmaril.SSA.RALockTranslation.Retired.Defs

/-! Composition of heap triples with private retired locations in Neel
Krishnaswami's RA resource model. Uses the existing RARawTriples lowering.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)]
  {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A}

omit [Infinite A] in
theorem supports_zeros : Supports (↑(∅ : Finset A) : Set A) (zeros A) := by
  refine supports_set fun π _ h hh x => ?_
  rcases hh (π⁻¹ x) with he | he <;> simp [he]

omit [Infinite A] in
theorem supports_retired (ht : Supports (↑t : Set A) Q) :
    Supports (↑t : Set A) (starPost Q (zeros A)) := by
  simpa only [Finset.coe_empty, Set.union_empty] using supports_starPost ht supports_zeros

/-- The existing retiring representation is exactly a disjoint extension by
a finite all-zero heap. One view is current for both domains. -/
theorem retired_split (τ : A) (h : Heap A) (w : WStore A (Val A)) :
    Represents true τ h w ↔ ∃ k u, k ∈ zeros A ∧ Join h k u ∧ w ∈ scA τ u.val := by
  constructor
  · rintro ⟨σ, hw, hσ⟩
    let δ (x : A) := if h.val x = none then σ x else none
    have dom : ∀ x, δ x ≠ none → x ∈ supp (𝔸 := A) w.val := fun x hx =>
      hw.dom (fun he => hx (by simp [δ, he]))
    let k : Heap A := ⟨(supp w.val).filter fun x => δ x ≠ none, δ,
      fun x => Finset.mem_filter.trans (and_iff_right_of_imp (dom x))⟩
    refine ⟨k, h.union k, ?_, Heap.join_iff.mpr ⟨?_, rfl⟩, ?_⟩
    · intro x
      change δ x = none ∨ δ x = _
      rcases hσ x with e | ⟨_, eh, e⟩
      · left
        by_cases hp : h.val x = none <;> simp [δ, e, hp]
      · exact .inr (by simp [δ, e, eh])
    · refine Finset.disjoint_left.mpr fun x hx hk => ?_
      exact (k.hdom x).mp hk (ite_eq_right ((h.hdom x).mp hx))
    · have he : (h.union k).val = σ := by
        funext x
        change (h.val x).or (δ x) = σ x
        cases ep : h.val x with
        | none => simp [δ, ep]
        | some v =>
          rcases hσ x with e | ⟨_, eh, _⟩
          · simp [e, ep]
          · cases ep.symm.trans eh
      rwa [he]
  · rintro ⟨k, u, hk, hj, hw⟩
    obtain ⟨_, rfl⟩ := Heap.join_iff.mp hj
    refine ⟨_, hw, fun x => ?_⟩
    cases h1 : h.val x with
    | some v => exact .inl (by simp [Heap.union, h1])
    | none =>
      rcases hk x with h2 | h2
      · exact .inl (by simp [Heap.union, h1, h2])
      · exact .inr ⟨rfl, rfl, by simp [Heap.union, h1, h2]⟩

omit [Nominal A X] in
/-- Move retirement into the source heap assertion. -/
theorem retired_post (τ : A) (Q : Set (X × Heap A)) :
    retiredPost τ Q = post τ (starPost Q (zeros A)) := by
  ext p
  constructor
  · rintro ⟨h, hq, hw⟩
    obtain ⟨k, u, hk, hj, hu⟩ := (retired_split τ h _).mp hw
    exact ⟨u, ⟨h, k, hq, hk, hj⟩, hu⟩
  · rintro ⟨u, ⟨h, k, hq, hk, hj⟩, hu⟩
    exact ⟨h, hq, (retired_split τ h _).mpr ⟨k, u, hk, hj, hu⟩⟩

omit [Infinite A] [Nominal A X] in
/-- Separate old and new retired locations may be kept in a single private part. -/
theorem retired_idempotent (Q : Set (X × Heap A)) :
    starPost (starPost Q (zeros A)) (zeros A) = starPost Q (zeros A) := by
  ext p
  constructor
  · rintro ⟨u, d, ⟨h, k, hh, hk, hj⟩, hd, hu⟩
    obtain ⟨b, hj', hf⟩ := join_assoc hj hu
    refine ⟨h, b, hh, ?_, hf⟩
    obtain ⟨_, rfl⟩ := Heap.join_iff.mp hj'
    intro y
    rcases hk y with e | e <;> rcases hd y with e' | e' <;> simp [Heap.union, e, e']
  · intro hp
    exact ⟨p.2, emp, hp, fun _ => .inl rfl, join_emp _⟩

/-- All heap operations, including logical free, may run with arbitrary
previously retired locations in the owned part. -/
theorem retired_body (τ : A) (hc : Supports (↑s : Set A) c) (hq : Supports (↑t : Set A) Q)
    (h : (heapMachine A).Triple c P Q) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (body El τ c)
      (pre τ (star P (zeros A))) (post τ (starPost Q (zeros A))) := by
  have h' := heap_thread τ hc (supports_retired hq) (Triple.frame hq supports_zeros h)
  rw [retired_post, retired_idempotent] at h'
  exact thread_embed raW_equivariant WStore.w1 (fun a _ => raW_localAct a) h'

omit [Infinite A] in
/-- Exchange two framed resources by separation algebra associativity. -/

theorem swap_parts (P G F : Set (Heap A)) : star (star P G) F = star (star P F) G := by
  have sub (U V : Set (Heap A)) : star (star P U) V ⊆ star (star P V) U := by
    rintro _ ⟨p, b, ⟨h, a, hh, ha, hj⟩, hb, hk⟩
    obtain ⟨q, hab, hq⟩ := join_assoc hj hk
    obtain ⟨p', hp, hr⟩ := join_assoc' hq (join_comm hab)
    exact ⟨p', a, ⟨h, b, hh, hb, hp⟩, ha, hr⟩
  exact Set.Subset.antisymm (sub G F) (sub F G)

omit [Infinite A] [Nominal A X] in
/-- Exchange two frames at the same reply. -/
theorem swap_posts (Q : Set (X × Heap A)) (G F : Set (Heap A)) :
    starPost (starPost Q G) F = starPost (starPost Q F) G := by
  ext p
  exact Set.ext_iff.mp (swap_parts {h | (p.1, h) ∈ Q} G F) p.2

/-- Keep retired histories with the private owner, never weakening the
resource required by registered exhale. -/
theorem retired_section {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (e : El i) (l τ : A)
    {G : Set (Heap A)} (hd : f.Determinate) (take : ∀ a, f.sat a ⊆ pre l G)
    (give : pre l G ⊆ f.sat e) {u : Finset A} (hg : Supports (↑u : Set A) G)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapMachine A).Triple c (star P G) (starPost Q G)) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (locked f l c τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) := by
  have hq : Supports (↑(t ∪ u) : Set A) (starPost Q G) := by
    rw [Finset.coe_union]
    exact supports_starPost ht hg
  have h := retired_body (El := El) l hs hq tr
  rw [swap_parts P G, swap_posts Q G] at h
  exact withLock_thread f e hd take give (supports_retired ht) h

/-- Whole local source section, with free and arbitrary precise guard. -/
theorem translate_retired (l τ : A) {F : Fam A Unit (Heap A)} (hf : F.Determinate)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple (heapSection F c) P Q) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A)))
      (locked (El := One) (i := ()) (resource l F) l c τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) := by
  exact retired_section (El := One) (i := ()) _ () l τ (resource_determinate l hf)
    (fun _ => Set.Subset.rfl) Set.Subset.rfl (fun π hp => F.funSupports π hp ())
    hs ht (section_elim hf hs ht tr)

/-- Retiring transport to the pinned named registry. -/
theorem registered_retired {L : Type} (g : Registry A L El) (i : L) (τ : A)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple (heapSection (heapFamily (g.inv i)) c) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (locked (g.family i) (g.key i) c τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) := by
  have h := retired_section (g.family i) (g.index i) (g.key i) τ (viewLock_determinate _ _ _ _)
    (fun a w hw => ((viewLock_sat _ _ _ _ a w).mp hw).2)
    (fun w hw => (viewLock_sat _ _ _ _ _ w).mpr ⟨rfl, hw⟩)
    (supports_guard _) hs ht (section_elim (heapFamily_determinate _) hs ht tr)
  exact ⟨registered_locked g i τ c, h.triple, h.sup, h.supQ⟩

/-- Private heap code composes with the retiring lock rule. -/
theorem outside_retired {L : Type} (g : Registry A L El) (τ : A)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapMachine A).Triple c P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (outside El c τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) := by
  exact outside_of_body g τ (supports_retired ht) (retired_body τ hs ht tr)

omit [Infinite A] [Nominal A X] in
/-- Rewriting this equality makes the iteration rule accept an invariant
and exit condition both carrying retired private histories. -/
theorem retire_sum {Y : Type} (R : Set (Y × Heap A)) (Q : Set (X × Heap A)) :
    starPost (sumPost R Q) (zeros A) = sumPost (starPost R (zeros A)) (starPost Q (zeros A)) := by
  ext ⟨x | y, _⟩ <;> rfl

end SSA.RALockTranslation.Proofs
