module

public import Silmaril.SSA.RALockTranslation.Tracked.Thms

/-! Comparing Neel Krishnaswami's two local readings of a critical
section (§§8.7–8). See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t D K : Finset A}

/-- Project the representative actually chosen by the step, including
its binder. Restriction equality cannot rename an old known name. -/
private theorem keep_project {O : Set (Res A (X × Heap A))}
    {B : Finset A} {x : X} {w : Heap A} {k : Kn A}
    (h : Res.mk B (x, w, k) ∈ keepSet O (Kn.some K)) :
    Res.mk B (x, w) ∈ O ∧ k = Kn.some K := by
  obtain ⟨C, y, z, hm, hd, eq⟩ := h
  obtain ⟨π, he, hf⟩ := Res.mk_eq_mk.mp eq.symm
  have hc : supp (𝔸 := A) (y, z, Kn.some K) = supp (y, z) ∪ supp (Kn.some K) := by
    rw [supp_prod, supp_prod, supp_prod, Finset.union_assoc]
  have eq' : Res.mk C (y, z) = Res.mk B (x, w) := by
    refine Res.mk_eq_mk.mpr ⟨π, congrArg (fun p => (p.1, p.2.1)) he, ?_⟩
    exact fun a ha => hf a (by rw [hc]; exact Finset.mem_union_left _ ha)
  have he' : π • Kn.some K = k := congrArg (fun p => p.2.2) he
  refine ⟨eq' ▸ hm, he'.symm.trans (supp_supports _ π ?_)⟩
  intro a ha
  exact (hf a (by rw [hc]; exact Finset.mem_union_right _ ha)).1 (Finset.disjoint_right.mp hd ha)

private theorem tracked_safe {w : Heap A}
    (h : (heapMachine A).Safe {emp} D c w (fun _ => Q)) :
    (tracked A).Safe {emp} D (trackedBody c) (w, Kn.some K) (fun _ => knPost Q) := by
  refine ⟨fun E u p => ∃ v, (heapMachine A).Safe {emp} E v p.1 (fun _ => Q) ∧
    u = trackedBody v ∧ p.2 = Kn.some K, ⟨c, h, rfl, rfl⟩, ?_⟩
  rintro E _ ⟨p, _⟩ ⟨v, hv, rfl, rfl⟩
  have hs : Supports (↑E : Set A) (trackedBody v) :=
    Tree.mapSig_supports (fun _ _ => rfl) (fun _ _ _ => HEq.rfl) hv.supports
  refine ⟨hs, fun x hx => ⟨hv.unfold.2.1 x (Tree.mapSig_eq_ret_iff.mp hx), K, rfl⟩, ?_⟩
  rintro _ _ ⟨g, _⟩ ⟨z, _⟩ rfl hj hg
  obtain rfl := join_func (join_emp _) hj
  obtain ⟨hg, rfl, rfl⟩ := known_join_some.mp hg
  obtain ⟨hn, hk⟩ := hv.unfold.2.2 emp p g z rfl (join_emp p) hg
  rcases Tree.cases v with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · erw [trackedBody, Tree.mapSig_bot]
    exact ⟨fun _ _ he => (Tree.bot_ne_node _ _ he).elim,
      fun _ _ _ _ ⟨_, _, _, _, he, _⟩ => (Tree.bot_ne_node _ _ he).elim⟩
  · erw [trackedBody, Tree.mapSig_ret]
    exact ⟨fun _ _ he => (Tree.ret_ne_node _ _ _ he).elim,
      fun _ _ _ _ ⟨_, _, _, _, he, _⟩ => (Tree.ret_ne_node _ _ _ he).elim⟩
  erw [trackedBody, Tree.mapSig_node]
  obtain ⟨O, ho⟩ := Option.ne_none_iff_exists'.mp (hn a κ rfl)
  have hkeep : (tracked A).step (trackedAct a) (z, Kn.some K) = some (keepSet O (Kn.some K)) := by
    change ((heapMachine A).step a z).map _ = _
    rw [ho]
    rfl
  refine ⟨fun _ _ he => by rw [← Tree.node_act_inj he, hkeep]; exact Option.some_ne_none _, ?_⟩
  rintro B N _ ⟨z', k'⟩ ⟨a', κ', O', b, he, ho', hm, hb, _, hz, rfl, rfl⟩ hd
  obtain rfl := Tree.node_act_inj he
  obtain rfl := Tree.node_inj he
  obtain rfl := Option.some.inj (hkeep.symm.trans ho')
  obtain ⟨hm', rfl⟩ := keep_project hm
  rw [supp_knownState, Finset.disjoint_union_right] at hz
  have hsupp : supp (𝔸 := A) (b, z', Kn.some K) = supp (b, z') ∪ K := by
    rw [supp_prod, supp_knownState, supp_prod, Finset.union_assoc]
  rw [hsupp] at hb
  have st : (heapMachine A).StepN (Tree.node a κ) z B (supp (𝔸 := A) (b, z')) (κ b) z' :=
    ⟨a, κ, O, b, rfl, ho, hm', fun i hi =>
      (Finset.mem_union.mp (hb hi)).resolve_right (Finset.disjoint_left.mp hz.2 hi),
      ⟨E, hv.supports, hd⟩, hz.1, rfl, rfl⟩
  obtain ⟨p', _, _, rfl, hj', hg', hv'⟩ := hk _ _ _ _ st hd
  obtain rfl := join_func (join_emp _) hj'
  refine ⟨(p', Kn.some K), emp, _, rfl, join_emp _, known_join_some.mpr ⟨hg', rfl, rfl⟩,
    κ b, Safe.mono (fun _ _ _ => Set.Subset.rfl) hv' ?_, rfl, rfl⟩
  rw [hsupp, supp_knownState]
  exact Finset.union_subset_union (Finset.union_subset_union_right Finset.subset_union_left)
    Finset.subset_union_left

/-- Lift a triple for a whole heap tree to the §8.8 machine. -/
theorem tracked_body (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapMachine A).Triple c P Q) :
    (tracked A).Triple (trackedBody c) (kn P) (knPost Q) := by
  refine Safe.triple₀ (withKnown_equivariant heap_equivariant) (supports_knPost ht) ?_
  rintro ⟨w, _⟩ ⟨hw, K, rfl⟩
  refine ⟨s ∪ t, tracked_safe (tr.safe (𝒜 := fun _ => True) Heap.w1
    (fun a _ => (heap_localAct a).persAct) ?_ ht (supports_mono Finset.subset_union_left hs)
    Finset.subset_union_right hw)⟩
  exact ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩

private theorem tracked_give (hf : F.Determinate) (ht : Supports (↑t : Set A) Q) (x : X) :
    (tracked A).Triple (trackedGive F x) {h | (x, h) ∈ knPost (starPost Q (F.sat ()))} (knPost Q) := by
  let a : (trackedSig A).Act := ⟨.inr (.give ()), F⟩
  let R := {h | (x, h) ∈ Q}
  have hr : Supports (↑(t ∪ supp x) : Set A) R := supports_slice ht x
  have hr' : Supports (↑(t ∪ supp x) : Set A) {z : Unit × Heap A | z.2 ∈ R ∧ z.1 = ()} :=
    supports_set fun π hp z hz => ⟨hr.smul_mem hp hz.1, rfl⟩
  have hrel := (triple_giveK (El := One) (s := ()) (M := heapMachine A) Heap.w1 hf () hr).1
  unfold trackedGive
  rw [Tree.node_eq_bind]
  rintro w ⟨⟨p, k, hp, hk, hj⟩, hw⟩
  refine Triple.bind (withKnown_equivariant heap_equivariant) (Tree.supports_op (supp_supports a))
    (supports_knPost hr') (supports_knPost ht) hrel ?_ w ⟨⟨k, p, hk, hp, join_comm hj⟩, hw⟩
  exact fun _ => Triple.ret (supports_knPost ht) (fun _ hz => ⟨hz.1.1, hz.2⟩)

private theorem supports_incoming (F : Fam A Unit (Heap A)) (D K : Finset A) :
    Supports (↑(D ∪ (K ∪ supp F)) : Set A) (incoming F D K) := by
  refine supports_set fun π hp k ⟨hk, hd⟩ => ?_
  have hd' := (Finset.disjoint_map π.toEmbedding).mpr hd
  rw [Finset.map_sdiff_perm, FinPerm.map_eq_of_fixes (B := K ∪ supp F)
    (fun a ha => hp a (Finset.mem_union_right _ ha)), FinPerm.map_eq_of_fixes (B := D)
    (fun a ha => hp a (Finset.mem_union_left _ ha)), ← supp_smul] at hd'
  exact ⟨Fam.smul_mem (fun a ha => hp a (by simp [ha])) hk, hd'⟩

private theorem supports_taken (F : Fam A Unit (Heap A)) (p : Heap A) (D K : Finset A)
    (hp : supp p ⊆ D) : Supports (↑(D ∪ (K ∪ supp F)) : Set A)
      {z : Unit × Heap A | z.2 ∈ star {p} (incoming F D K)} := by
  refine supports_set fun π hπ _ ⟨r, k, hr, hk, hj⟩ => ?_
  have he : π • r = p := by
    rw [Set.mem_singleton_iff.mp hr, supp_supports p π (fun a ha => hπ a (Finset.mem_union_left _ (hp ha)))]
  exact ⟨π • r, π • k, he, (supports_incoming F D K).smul_mem hπ hk, NomSepAlg.join_smul π hj⟩

/-- As in Krishnaswami's `takeKSet_rep`, freshen bound names against the
client while fixing the initial whole, family, knowledge and outcome.
Keep the bound on the names of the *particular guard* selected. -/
private theorem tracked_take (F : Fam A Unit (Heap A)) (p : Heap A) (D K : Finset A)
    (hp : supp p ⊆ D) :
    let a : (trackedSig A).Act := ⟨.inr (.take ()), F⟩
    (tracked A).Triple (Tree.op a) {(p, Kn.some K)}
      (knPost {z : Unit × Heap A | z.2 ∈ star {p} (incoming F D K)}) := by
  let T := D ∪ (K ∪ supp F)
  have hq := supports_taken F p D K hp
  refine Triple.op ?_
  rintro _ rfl ⟨g, _⟩ ⟨w, _⟩ hj
  obtain ⟨hj, rfl, rfl⟩ := known_join_some.mp hj
  refine ⟨takeKSet F w K, rfl, fun o ho => ?_⟩
  have hs := takeKSet_supp ho
  obtain ⟨⟨⟩, k, u, hk, hu, hd, he⟩ := ho
  erw [supp_prod, supp_unit, Finset.empty_union] at hd he
  let B := supp k \ (K ∪ supp F)
  have avoid : Disjoint B (supp F ∪ (supp w ∪ K)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hn := (Finset.mem_sdiff.mp ha).2
    have hw := Finset.disjoint_left.mp hd ha
    simp only [Finset.mem_union] at hn hb
    tauto
  obtain ⟨π, fix, fresh⟩ := exists_fresh_perm _ _ (T ∪ supp g) avoid
  have hw : π • w = w := smul_eq_of_fixes_supp fun a ha => fix a (by simp [ha])
  have hF : ∀ a ∈ supp F, π a = a := fun a ha => fix a (by simp [ha])
  have hh : π • k ∈ incoming F D K := by
    refine ⟨Fam.smul_mem hF hk, ?_⟩
    have hm := FinPerm.map_eq_of_fixes (B := K ∪ supp F) (π := π) (fun a ha =>
      fix a (by simp only [Finset.mem_union] at ha ⊢; tauto))
    rw [supp_smul, ← hm, ← Finset.map_sdiff_perm]
    exact fresh.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
  have hj' := NomSepAlg.join_smul π hu
  rw [hw] at hj'
  obtain ⟨z, hz, hg⟩ := join_assoc (join_comm hj) hj'
  let K' := (K ∪ supp k).map π.toEmbedding
  refine ⟨B.map π.toEmbedding, (), (z, Kn.some K'), (π • u, Kn.some K'), ?_, ?_,
    ⟨T, supports_knPost hq, fresh.mono_right Finset.subset_union_left⟩,
    known_join_some.mpr ⟨join_comm hg, rfl, rfl⟩, ⟨p, π • k, rfl, hh, hz⟩, K', rfl⟩
  · erw [← supp_supports o π (fun a ha => fix a (hs ha)), he, Res.smul_mk]
    rfl
  · rw [supp_knownNone]
    exact fresh.mono_right Finset.subset_union_right

/-- Exact body contract for one private heap and initial known set.
Only the incoming resource is restricted. Release may loan out any
heap satisfying the original guard. -/
theorem tracked_at_iff (p : Heap A) (K : Finset A) (hf : F.Determinate)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q) :
    (tracked A).Triple (trackedSection F c) {(p, Kn.some K)} (knPost Q) ↔
      (heapMachine A).Triple c (star {p} (incoming F (supp p ∪ s ∪ t) K))
        (starPost Q (F.sat ())) := by
  refine ⟨tracked_at_elim p K hf hs ht, fun tr => ?_⟩
  let D := supp p ∪ s ∪ t
  have hq : Supports (↑(t ∪ supp F) : Set A) (starPost Q (F.sat ())) := by
    rw [Finset.coe_union]
    exact supports_starPost ht (fun π hp => F.funSupports π hp ())
  have hc : Supports (↑s : Set A) (trackedBody c) :=
    Tree.mapSig_supports (fun _ _ => rfl) (fun _ _ _ => HEq.rfl) hs
  have hb := Triple.bind (withKnown_equivariant heap_equivariant) hc
    (supports_knPost hq) (supports_knPost ht) (tracked_body hs hq tr) (tracked_give hf ht)
  let a : (trackedSig A).Act := ⟨.inr (.take ()), F⟩
  unfold trackedSection
  rw [Tree.node_eq_bind]
  have hp : supp p ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  exact Triple.bind (withKnown_equivariant heap_equivariant) (Tree.supports_op (supp_supports a))
    (supports_knPost (supports_taken F p D K hp)) (supports_knPost ht)
    (tracked_take F p D K hp) (fun _ => hb)

/-- Checking all initial knowledge sets is exact for a bracketed
section with an ordinary heap body and a knowledge-independent post. -/
theorem tracked_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (tracked A).Triple (trackedSection F c) (kn P) (knPost Q) ↔
      (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) := by
  refine ⟨tracked_elim hf hs ht, fun tr => ?_⟩
  rintro ⟨p, _⟩ ⟨hp, K, rfl⟩
  refine (tracked_at_iff p K hf hs ht).mpr ?_ _ rfl
  rintro _ ⟨v, k, he, hk, hj⟩
  rw [Set.mem_singleton_iff.mp he] at hj
  exact tr _ ⟨p, k, hp, hk.1, hj⟩

/-- For each private heap it suffices to check one specific K.
This does not require knowing all the names the lock could lend. -/
theorem tracked_one_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (∀ p ∈ P, (tracked A).Triple (trackedSection F c)
      {(p, Kn.some ((supp p ∪ s ∪ t) \ supp F))} (knPost Q)) ↔
      (tracked A).Triple (trackedSection F c) (kn P) (knPost Q) := by
  constructor
  · intro tr
    refine (tracked_iff hf hs ht).mpr (tracked_cover hf hs ht fun p hp _ _ _ _ => ⟨_, ?_, tr p hp⟩)
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hn := (Finset.mem_sdiff.mp ha).2
    exact hn (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, fun e => hn (Finset.mem_union_right _ e)⟩))
  · rintro tr p hp _ rfl
    exact tr _ ⟨hp, _, rfl⟩

/-- Equivalence of the §8.7 and §8.8 section triples. The local
machines may have different individual outcomes. -/
theorem readings_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (tracked A).Triple (trackedSection F c) (kn P) (knPost Q) ↔
      (heapThreads A).Triple (heapSection F c) P Q := by
  exact (tracked_iff hf hs ht).trans (section_iff hf hs ht).symm

end SSA.RALockTranslation.Proofs
