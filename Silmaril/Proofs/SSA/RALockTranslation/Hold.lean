module

public import Silmaril.SSA.RALockTranslation.Hold.Defs

/-! Framing a finite set of reserved lock views through Neel
Krishnaswami's named RA operations. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L X : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] [DecidableEq L] [Nominal A X]
  {P : Set (Heap A)} {Q : Set (X × Heap A)} {s : Finset A} (g : Registry A L El)

/-- Reserve support is bounded by the keys of the held locks alone. -/
theorem supports_reserves (F : Finset L) :
    Supports (↑(F.image g.key) : Set A) (reserves g F) := by
  refine supports_set fun π hp _ hs => ?_
  change BigStar _ F _ at hs ⊢
  induction hs with
  | nil =>
    rw [NomSepAlg.smul_emp]
    exact .nil
  | @cons F i r p w hn hr hr' hj ih =>
    refine .cons hn ((supports_reserve (g.key i)).smul_mem ?_ hr) (ih ?_) (NomSepAlg.join_smul π hj)
    · intro x hx
      have : x = g.key i := Finset.mem_singleton.mp hx
      exact hp x (by simp [this])
    · intro x hx
      exact hp x (by rw [Finset.image_insert]; exact Finset.mem_insert_of_mem hx)

theorem supports_holding (τ : A) (F : Finset L) (hp : Supports (↑s : Set A) P) :
    Supports (↑(insert τ s ∪ F.image g.key) : Set A) (holding g τ P F) := by
  refine supports_set fun π hf _ ⟨p, r, hh, hr, hj⟩ => ?_
  exact ⟨π • p, π • r, (supports_pre τ hp).smul_mem (fun a ha => hf a (Finset.mem_union_left _ ha)) hh,
    (supports_reserves g F).smul_mem (fun a ha => hf a (Finset.mem_union_right _ ha)) hr,
    NomSepAlg.join_smul π hj⟩

/-- With no held locks, recover the original thread representation. -/
theorem holding_empty (τ : A) (P : Set (Heap A)) : holding g τ P ∅ = pre τ P := by
  ext w
  constructor
  · rintro ⟨p, f, hp, hf, hj⟩
    have nil {T : Finset L} (h : f ∈ reserves g T) : T = ∅ → f = emp := by
      cases h with
      | nil => exact fun _ => rfl
      | cons => simp
    rw [nil hf rfl] at hj
    rwa [← join_func (join_emp p) hj]
  exact fun hp => ⟨w, emp, hp, BigStar.nil, join_emp _⟩

/-- Execute any supported key-preserving thread with all held views
framed. This includes arbitrary heap bodies with retirement. -/
theorem reserve_frame (τ : A) (F : Finset L)
    {b : Tree (raLockSig A (Val A) El).R X}
    (ht : (raLockM A (Val A) El).Thread (Registered g) b (pre τ P) (post τ Q)) :
    (raLockM A (Val A) El).Thread (Registered g) b (holding g τ P F)
      (starPost (post τ Q) (reserves g F)) := by
  obtain ⟨s, hs⟩ := ht.supQ
  have hr := supports_reserves g F
  refine ⟨ht.acts, Triple.frame hs hr ht.triple, ht.sup, ⟨s ∪ F.image g.key, ?_⟩⟩
  rw [Finset.coe_union]
  exact supports_starPost hs hr

omit [DecidableEq L] in
private theorem transfer_acts (u v : A) : Acts (Registered g) (transfer El u v) :=
  Acts.bind (Acts.op (.mem _)) fun _ => Acts.op (.mem _)

/-- Add one reservation. The returned histories are current at τ. -/
theorem borrow_thread (i : L) (τ : A) (F : Finset L) (hi : i ∉ F) (hp : Supports (↑s : Set A) P) :
    (raLockM A (Val A) El).Thread (Registered g) (borrow (g.family i) (g.key i) τ)
      (holding g τ P F) {z | z.2 ∈ holding g τ (star P (guard (g.inv i))) (insert i F)} := by
  have hp' := supports_owned hp (supports_guard (g.inv i))
  have hq := supports_snd_mem (B := Unit) (supports_holding g τ (insert i F) hp')
  refine ⟨Acts.bind (Acts.op (.take i)) (fun _ => transfer_acts g _ _), ?_, ?_, ⟨_, hq⟩⟩
  · have hr := supports_reserves g F
    have ht := supports_starPost (supports_snd_mem (B := Unit) (supports_pre τ hp')) (supports_reserve (g.key i))
    rw [← Finset.coe_union] at ht
    have hm := supports_starPost ht hr
    rw [← Finset.coe_union] at hm
    have tr := borrow_triple (g.family i) (g.key i) τ
      (fun a w hw => ((viewLock_sat _ _ _ _ a w).mp hw).2) hp (supports_guard (g.inv i))
    refine Triple.conseq raLockM_equivariant hm hq (Triple.frame ht hr tr) Set.Subset.rfl ?_
    rintro _ ⟨u, r, ⟨p, a, hp, ha, hj⟩, hr, hj'⟩
    obtain ⟨z, hh, hz⟩ := join_assoc hj hj'
    exact ⟨p, z, hp, BigStar.cons hi ha hr hh, hz⟩
  let a : (raLockSig A (Val A) El).Act := ⟨.inr (g.sort i), g.family i⟩
  refine ⟨supp a ∪ {g.key i, τ}, ?_⟩
  rw [Finset.coe_union]
  exact Tree.supports_bind (Tree.supports_op (supp_supports a))
    (fun π hπ _ => supports_transfer (g.key i) τ π hπ)

/-- Return any one held resource. Remaining reservations are framed. -/
theorem returnLock_thread (i : L) (τ : A) (F : Finset L) (hi : i ∈ F) (hp : Supports (↑s : Set A) P) :
    (raLockM A (Val A) El).Thread (Registered g) (returnLock (g.family i) (g.key i) τ)
      (holding g τ (star P (guard (g.inv i))) F)
      {z | z.2 ∈ holding g τ P (F.erase i) ∧ z.1 = g.index i} := by
  have hq := supports_eq_and (supports_holding g τ (F.erase i) hp) (g.index i)
  have ht := supports_eq_and (supports_pre τ hp) (g.index i)
  simp only [and_comm (a := _ = g.index i)] at hq ht
  refine ⟨(transfer_acts g _ _).bind (fun _ => Acts.op (.give i)), ?_, ?_, ⟨_, hq⟩⟩
  · have hr := supports_reserves g (F.erase i)
    have hm := supports_starPost ht hr
    rw [← Finset.coe_union] at hm
    have tr := returnLock_triple (g.family i) (g.index i) (g.key i) τ (viewLock_determinate _ _ _ _)
      (fun w hw => (viewLock_sat _ _ _ _ _ w).mpr ⟨rfl, hw⟩) hp
    refine Triple.conseq raLockM_equivariant hm hq (Triple.frame ht hr tr) ?_ ?_
    · rintro w ⟨p, q, hp, hq, hj⟩
      obtain ⟨r, f, hr, hf, hq'⟩ := BigStar.erase hq hi
      obtain ⟨u, hu, hu'⟩ := join_assoc' hj hq'
      exact ⟨u, f, ⟨p, r, hp, hr, hu⟩, hf, hu'⟩
    rintro _ ⟨p, r, ⟨hp, he⟩, hr, hj⟩
    exact ⟨⟨p, r, hp, hr, hj⟩, he⟩
  let a : (raLockSig A (Val A) El).Act := ⟨.inl (.inr (.exhale (g.sort i))), g.family i⟩
  refine ⟨{τ, g.key i} ∪ supp a, ?_⟩
  rw [Finset.coe_union]
  exact Tree.supports_bind (supports_transfer τ (g.key i))
    (fun π hπ _ => Tree.supports_op (supp_supports a) π hπ)

end SSA.RALockTranslation.Proofs
