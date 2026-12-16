module

public import Silmaril.SSA.RALockTranslation.Separate.Defs

/-! Independent semantic lock contracts for Neel Krishnaswami's
heap threads and their RA counterparts (§§8.7, 9.4(d)).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] [DecidableEq L] {P R : Set (Heap A)} {s t : Finset A}
  {F : Fam A Unit (Heap A)}

/-- All fitting guard heaps enter. No prior release is required. -/
theorem takeOnly_iff (hp : Supports (↑s : Set A) P) (hr : Supports (↑t : Set A) R) :
    (heapThreads A).Triple (takeOnly F) P {z | z.2 ∈ R} ↔ star P (F.sat ()) ⊆ R := by
  constructor
  · rintro tr w ⟨p, r, hh, hk, hj⟩
    have ex : (heapThreads A).Exits (takeOnly F) p ∅ () w :=
      exits_op_iff.mpr ⟨_, rfl, ⟨(), r, w, hk, hj, rfl⟩, Finset.empty_subset _,
        Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
    obtain ⟨_, hj, hh⟩ := tr.exits (supports_snd_mem hr) hh (join_emp _) ex (Finset.disjoint_empty_left _)
    rwa [join_func (join_emp _) hj] at hh
  intro h
  refine Triple.conseq (withTake_equivariant (withGhost_equivariant heap_equivariant))
    (supports_inhalePost F hp) (supports_snd_mem hr) (triple_take (El := One) (s := ()) F hp)
    Set.Subset.rfl ?_
  rintro _ ⟨r, p, hr, hp, hj⟩
  exact h ⟨p, r, hp, hr, join_comm hj⟩

/-- A heap exhale requires a real partition but no previous acquisition. -/
theorem giveOnly_iff (hd : F.Determinate) (hr : Supports (↑t : Set A) R) :
    (heapThreads A).Triple (giveOnly F) P {z | z.2 ∈ R} ↔ P ⊆ star R (F.sat ()) := by
  constructor
  · intro tr w hw
    have hn : ((heapMachine A).withGhost One).step ⟨.inr (.exhale ()), F⟩ w ≠ none :=
      fun e => (tr w hw emp w (join_emp _)).1 ⟨_, _, _, _, .refl _ _, rfl, e⟩
    obtain ⟨r, p, hk, hj, hx⟩ :=
      exhale_hrel (M₀ := heapMachine A) (El := One) (s := ()) Heap.w1 F () hd (fun _ _ _ => rfl) w hn
    obtain ⟨O, ho, hm⟩ := hx () rfl
    have ex : (heapThreads A).Exits (giveOnly F) w ∅ () p :=
      exits_op_iff.mpr ⟨O, ho, hm, Finset.empty_subset _,
        Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
    obtain ⟨_, hj', hh⟩ := tr.exits (supports_snd_mem hr) hw (join_emp _) ex (Finset.disjoint_empty_left _)
    rw [join_func (join_emp _) hj'] at hh
    exact ⟨p, r, hh, hk, hj⟩
  intro h
  have he : Supports (↑t : Set A) {z : Unit × Heap A | z.2 ∈ R ∧ z.1 = ()} :=
    supports_set fun π hp z hz => ⟨hr.smul_mem hp hz.1, rfl⟩
  refine Triple.conseq (withTake_equivariant (withGhost_equivariant heap_equivariant))
    he (supports_snd_mem hr) (Triple.withTake (triple_exhale (El := One) (s := ()) Heap.w1 hd () hr).1)
    ?_ (fun _ hz => hz.1)
  intro w hw
  obtain ⟨u, k, hu, hk, hj⟩ := h hw
  exact ⟨k, u, hk, hu, join_comm hj⟩

private theorem holding_mono (g : Registry A L El) (τ : A) (K : Finset L) (sub : P ⊆ R) :
    holding g τ P K ⊆ holding g τ R K := by
  rintro _ ⟨a, b, ⟨h, hh, hw⟩, hb, hj⟩
  exact ⟨a, b, ⟨h, sub hh, hw⟩, hb, hj⟩

/-- Transfer a §8.7 take triple and record the newly held lock. -/
theorem borrow_of (g : Registry A L El) (i : L) (τ : A) (K : Finset L) (hi : i ∉ K)
    (hp : Supports (↑s : Set A) P) (hr : Supports (↑t : Set A) R)
    (tr : (heapThreads A).Triple (takeOnly (heapFamily (g.inv i))) P {z | z.2 ∈ R}) :
    (raLockM A (Val A) El).Thread (Registered g) (borrow (g.family i) (g.key i) τ)
      (holding g τ P K) {z | z.2 ∈ holding g τ R (insert i K)} := by
  have h := borrow_thread g i τ K hi hp
  have hs := supports_snd_mem (B := Unit) (supports_holding g τ (insert i K) hr)
  obtain ⟨t, ht⟩ := h.supQ
  exact ⟨h.acts, Triple.conseq raLockM_equivariant ht hs h.triple Set.Subset.rfl
    (fun _ hw => holding_mono g τ _ ((takeOnly_iff hp hr).mp tr) hw), h.sup, ⟨_, hs⟩⟩

/-- Transfer a §8.7 exhale triple, consuming one reservation. -/
theorem returnLock_of (g : Registry A L El) (i : L) (τ : A) (K : Finset L) (hi : i ∈ K)
    (hr : Supports (↑t : Set A) R)
    (tr : (heapThreads A).Triple (giveOnly (heapFamily (g.inv i))) P {z | z.2 ∈ R}) :
    (raLockM A (Val A) El).Thread (Registered g) (returnLock (g.family i) (g.key i) τ)
      (holding g τ P K) {z | z.2 ∈ holding g τ R (K.erase i) ∧ z.1 = g.index i} := by
  have h := returnLock_thread g i τ K hi hr
  have sub := (giveOnly_iff (heapFamily_determinate _) hr).mp tr
  exact ⟨h.acts, fun w hw => h.triple w (holding_mono g τ K sub hw), h.sup, h.supQ⟩

/-- A sole current thread view cannot stand in for the lock's reserved
view. The fork can succeed, but the next join faults. -/
theorem returnLock_missing {τ l : A} (hne : τ ≠ l) {h : Heap A} {w : WStore A (Val A)}
    (hw : w ∈ scA τ h.val) :
    (raLockM A (Val A) One).Faults (returnLock (El := One) (i := ()) (resource l F) l τ) w := by
  let a : (raLockSig A (Val A) One).Act := ⟨.inl (.inr (.exhale ())), resource l F⟩
  by_contra hn
  have safe := not_faults_of_bind raLockM_equivariant
    (fun π hπ _ => Tree.supports_op (supp_supports a) π hπ) hn
  apply safe
  obtain ⟨U, ht, _, hsc⟩ := hw
  obtain ⟨n, z, hd, st⟩ := fork_avoiding {τ, l} ht
  have hnl : l ≠ n := fun h => Finset.disjoint_left.mp hd (Finset.mem_singleton.mpr h) (by simp)
  have hcopy := (fork_copy ht st).2.2
  have bad : (raW A (Val A)).step ⟨.join, (l, n)⟩ z = none := by
    by_contra hn
    obtain ⟨_, _, _, he, _⟩ := join_ne_none_iff.mp (sub_step_ne_none.mp hn)
    rw [hcopy, Store.put_val_ne _ _ hnl] at he
    rcases hsc l hne.symm with ⟨_, he'⟩ | ⟨_, _, _, _, he', _⟩ <;> rw [he'] at he <;> cases he
  have hs := supports_transfer (El := One) τ l
  unfold transfer memOp at hs ⊢
  erw [← Tree.node_eq_bind] at hs ⊢
  exact Halts.step (mem_head _ hs st hd) ⟨_, _, _, _, .refl _ _, rfl, bad⟩

/-- A compatible heap can be given away without first taking it.
The same contract under the bare heap representation fails for
this RA release, regardless of the requested RA post. -/
theorem release_without_view (τ l : A) (hne : τ ≠ l) (hd : F.Determinate) {h : Heap A}
    (hh : h ∈ F.sat ()) (hτ : h.val τ = none) (R : Set (Unit × WStore A (Val A))) :
    (heapThreads A).Triple (giveOnly F) {h} {z | z.2 = Heap.empty} ∧
    ¬ (raLockM A (Val A) One).Triple (returnLock (El := One) (i := ()) (resource l F) l τ)
      (pre τ {h}) R := by
  constructor
  · refine (giveOnly_iff hd (supports_emp (𝔸 := A) (W := Heap A))).mpr ?_
    rintro _ rfl
    exact ⟨emp, _, rfl, hh, join_comm (join_emp _)⟩
  obtain ⟨w, hw⟩ := (scA_nonempty_iff τ h).mpr hτ
  exact fun tr => (tr w ⟨h, rfl, hw⟩ emp w (join_emp _)).1 (returnLock_missing hne hw)

end SSA.RALockTranslation.Proofs
