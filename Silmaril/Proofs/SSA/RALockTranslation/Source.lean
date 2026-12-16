module

public import Silmaril.SSA.RALockTranslation.Source.Defs

/-! Elimination of a whole local heap critical section in Neel Krishnaswami's
unrestricted take model (§8.7). See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A}

omit [Infinite A] in
theorem heapFamily_determinate (I : HInv A (Val A)) : (heapFamily I).Determinate := by
  intro w b p d q a a' hj hk hp hq
  have eq : p = q := by
    refine Heap.ext_val (funext fun x => ?_)
    have ha := I.dom p.val q.val hp hq x
    cases e : p.val x with
    | none => exact (ha.mp e).symm
    | some v =>
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (fun hn => by rw [ha.mpr hn] at e; cases e)
      rw [hu, ← Heap.join_val (join_comm hj) e, Heap.join_val (join_comm hk) hu]
  subst q
  exact ⟨rfl, join_cancel hj hk⟩

omit [Nominal A X] in
/-- Embedded heap trees respect the local action discipline. -/
theorem heap_acts (c : Tree (heapSig A).R X) :
    Acts (TAct One (heapMachine A)) (embed A (Heap A) One c) := by
  exact acts_embed (P := fun _ => True) (fun a _ => TAct.base _ (GAct.loc (GLocal.base a (heap_localAct a))))
      ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩

omit [Nominal A X] in
/-- Take and determinate exhale preserve the thread action discipline. -/
theorem bracket_acts {b : Tree (sourceSig A).R X} (hf : F.Determinate)
    (h : Acts (TAct One (heapMachine A)) b) :
    Acts (TAct One (heapMachine A)) (bracket F b) := by
  unfold bracket
  erw [Tree.node_eq_bind]
  refine Acts.bind (Acts.op (TAct.take (El := One) (s := ()) F)) fun _ => h.bind fun x => ?_
  unfold release
  erw [Tree.node_eq_bind]
  exact Acts.bind (Acts.op (TAct.base _ (GAct.loc (GLocal.exhale (El := One) (s := ()) F hf)))) fun _ => Acts.ret _ _

/-- Wrapping a thread adds at most the support of its guard. -/
theorem supports_bracket {b : Tree (sourceSig A).R X} (hs : Supports (↑s : Set A) b) :
    Supports (↑(supp F ∪ s) : Set A) (bracket F b) := by
  intro π hp
  have hf := supp_supports F π (fun a ha => hp a (Finset.mem_union_left _ ha))
  have hc := hs π (fun a ha => hp a (Finset.mem_union_right _ ha))
  unfold bracket
  rw [Tree.smul_node]
  refine Tree.node_congr (by change (⟨.inr (), π • F⟩ : (sourceSig A).Act) = _; rw [hf])
    fun _ _ _ => ?_
  erw [Tree.smul_bind, hc]
  congr 1
  funext x
  unfold release
  rw [Tree.smul_node]
  refine Tree.node_congr (by change (⟨.inl (.inr (.exhale ())), π • F⟩ : (sourceSig A).Act) = _; rw [hf])
    fun _ _ _ => ?_
  rw [Tree.smul_ret, smul_inv_smul]

private theorem alone {a : (sourceSig A).Act} {k : (sourceSig A).R a → Tree (sourceSig A).R X}
    {D : Finset A} {u v : Heap A} {b : (sourceSig A).Ret a.kind}
    {O : Set (Res A ((sourceSig A).Ret a.kind × Heap A))}
    (hs : (heapThreads A).Safe {emp} D (Tree.node a k) u (fun _ => Q))
    (ho : (heapThreads A).step a u = some O) (hm : Res.mk ∅ (b, v) ∈ O) :
    (heapThreads A).Safe {emp} (D ∪ supp u ∪ supp (b, v)) (k b) v (fun _ => Q) := by
  have hd := Finset.disjoint_empty_left D
  have st : (heapThreads A).StepN (Tree.node a k) u ∅ (supp (b, v)) (k b) v :=
    ⟨a, k, O, b, rfl, ho, hm, Finset.empty_subset _, ⟨D, hs.supports, hd⟩,
      Finset.disjoint_empty_left _, rfl, rfl⟩
  obtain ⟨v', _, z, rfl, h₁, h₂, hk⟩ :=
    (hs.unfold.2.2 emp u emp u rfl (join_emp _) (join_emp _)).2 _ _ _ _ st hd
  have e := (join_func (join_emp _) h₁).trans (join_func (join_emp _) h₂)
  exact e ▸ hk

private theorem invert_release {c : Tree (sourceSig A).R X} {D : Finset A} {h : Heap A} (hf : F.Determinate)
    (hs : Supports (↑D : Set A) c)
    (hsafe : (heapThreads A).Safe {emp} D (c.bind (release F)) h (fun _ => Q)) :
    (heapThreads A).Safe {emp} D c h (fun _ => starPost Q (F.sat ())) := by
  refine ⟨fun E u k => Supports (↑E : Set A) u ∧
    (heapThreads A).Safe {emp} E (u.bind (release F)) k (fun _ => Q),
    ⟨hs, hsafe⟩, ?_⟩
  rintro E u k ⟨hu, safe⟩
  refine ⟨hu, ?_, ?_⟩
  · rintro x rfl
    erw [Tree.ret_bind] at safe
    have hn := (safe.unfold.2.2 emp k emp k rfl (join_emp _) (join_emp _)).1 _ _ rfl
    obtain ⟨r, k', hr, hj, hx⟩ :=
      exhale_hrel (M₀ := heapMachine A) (El := One) (s := ()) Heap.w1 F () hf (fun _ _ _ => rfl) k hn
    obtain ⟨O, ho, hm⟩ := hx () rfl
    exact ⟨k', r, (alone safe ho hm).ret_mem, hr, hj⟩
  intro p kp g w hi hj hg
  constructor
  · rintro a κ rfl
    erw [Tree.bind_node] at safe
    exact (safe.unfold.2.2 p kp g w hi hj hg).1 _ _ rfl
  intro B N u' w' st hd
  have hs' := supports_mono (t := E ∪ supp w ∪ N)
    (Finset.union_subset_union_left Finset.subset_union_left) (st.supports hu)
  obtain ⟨a, κ, O, b, rfl, ho, hm, hb, _, hw, rfl, en⟩ := st
  erw [Tree.bind_node] at safe
  let f : (sourceSig A).R a → Tree (sourceSig A).R X :=
    fun z => (κ z).bind (release F)
  have st' : (heapThreads A).StepN (Tree.node a f) w B N (f b) w' :=
    ⟨a, f, O, b, rfl, ho, hm, hb, ⟨E, safe.supports, hd⟩, hw, rfl, en⟩
  obtain ⟨z, p', zp, hi', hj', hg', safe'⟩ := (safe.unfold.2.2 p kp g w hi hj hg).2 _ _ _ _ st' hd
  exact ⟨z, p', zp, hi', hj', hg', hs', safe'⟩

private theorem invert_embed {D : Finset A} {h : Heap A}
    (hs : Supports (↑D : Set A) c)
    (hsafe : (heapThreads A).Safe {emp} D (embed A (Heap A) One c) h (fun _ => Q)) :
    (heapMachine A).Safe {emp} D c h (fun _ => Q) := by
  refine ⟨fun E u k => Supports (↑E : Set A) u ∧
    (heapThreads A).Safe {emp} E (embed A (Heap A) One u) k (fun _ => Q),
    ⟨hs, hsafe⟩, ?_⟩
  rintro E u k ⟨hu, safe⟩
  refine ⟨hu, ?_, ?_⟩
  · rintro x rfl
    erw [embed, Tree.mapSig_ret] at safe
    exact safe.ret_mem
  intro p kp g w hi hj hg
  constructor
  · rintro a κ rfl
    erw [embed, Tree.mapSig_node] at safe
    exact (safe.unfold.2.2 p kp g w hi hj hg).1 _ _ rfl
  intro B N u' w' st hd
  have hs' := supports_mono (t := E ∪ supp w ∪ N)
    (Finset.union_subset_union_left Finset.subset_union_left) (st.supports hu)
  obtain ⟨a, κ, O, b, rfl, ho, hm, hb, _, hw, rfl, en⟩ := st
  erw [embed, Tree.mapSig_node] at safe
  let f : (sourceSig A).R (baseAct A _ One a) → Tree (sourceSig A).R X :=
    fun z => embed A (Heap A) One (κ z)
  have st' : (heapThreads A).StepN (Tree.node (baseAct A _ One a) f) w B N (f b) w' :=
    ⟨baseAct A _ One a, f, O, b, rfl, ho, hm, hb, ⟨E, safe.supports, hd⟩, hw, rfl, en⟩
  obtain ⟨z, p', zp, hi', hj', hg', safe'⟩ := (safe.unfold.2.2 p kp g w hi hj hg).2 _ _ _ _ st' hd
  exact ⟨z, p', zp, hi', hj', hg', hs', safe'⟩

/-- Ordinary code has the same triples in the heap and local thread machines. -/
theorem heap_embed_iff (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (embed A (Heap A) One c) P Q ↔ (heapMachine A).Triple c P Q := by
  constructor
  · intro h
    have hb : Supports (↑s : Set A) (embed A (Heap A) One c) :=
      fun π hp => by rw [smul_embed, hs π hp]
    refine Safe.triple₀ heap_equivariant ht fun w hw => ⟨s ∪ t, ?_⟩
    exact invert_embed (supports_mono Finset.subset_union_left hs)
      (h.safe Heap.w1 (fun _ ha => TAct.persAct Heap.w1 ha) (heap_acts c) ht
        (supports_mono Finset.subset_union_left hb) Finset.subset_union_right hw)
  intro h
  exact (thread_embed (El := One) (B := fun _ => True) heap_equivariant Heap.w1
    (fun a _ => heap_localAct a)
    ⟨⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩, h, ⟨s, hs⟩, ⟨t, ht⟩⟩).triple

/-- Eliminate or introduce one critical section with a thread body.
Acquisition ranges over all compatible guard heaps. -/
theorem bracket_iff {b : Tree (sourceSig A).R X} (hf : F.Determinate)
    (ha : Acts (TAct One (heapMachine A)) b) (hs : Supports (↑s : Set A) b)
    (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (bracket F b) P Q ↔
      (heapThreads A).Triple b (star P (F.sat ())) (starPost Q (F.sat ())) := by
  have he := withTake_equivariant (El := One) (withGhost_equivariant (El := One) (heap_equivariant (𝔸 := A)))
  have hq : Supports (↑(t ∪ supp F) : Set A) (starPost Q (F.sat ())) := by
    rw [Finset.coe_union]
    exact supports_starPost ht (fun π hp => F.funSupports π hp ())
  constructor
  · intro h
    refine Safe.triple₀ he hq ?_
    rintro z ⟨w, k, hw, hk, hj⟩
    let D := supp F ∪ s ∪ t
    have hs' := h.safe Heap.w1 (fun _ ha => TAct.persAct Heap.w1 ha) (bracket_acts hf ha) ht
      (supports_mono (t := D) Finset.subset_union_left (supports_bracket hs)) Finset.subset_union_right hw
    have hs'' := alone hs' rfl (show Res.mk ∅ ((), z) ∈ takeSet F w from ⟨(), k, z, hk, hj, rfl⟩)
    exact ⟨_, invert_release hf (supports_mono (fun a ha => by simp [D, ha]) hs) hs''⟩
  intro h
  unfold bracket release
  simp only [Tree.node_eq_bind]
  intro w hw
  have hp : Supports (↑(supp (𝔸 := A) w) : Set A) ({w} : Set (Heap A)) :=
    supports_set fun π hp _ he => by rw [Set.mem_singleton_iff.mp he, supp_supports w π hp]; rfl
  refine (triple_critical (El := One) (s := ()) heap_equivariant Heap.w1 F hf () hp
    (fun π hp _ => hs π hp) ht fun _ => ?_) w rfl
  refine Triple.conseq he
    hq (supports_critPost (El := One) (s := ()) F () ht) h ?_ ?_
  · rintro _ ⟨r, _, hr, rfl, hj⟩
    exact ⟨_, r, hw, hr, join_comm hj⟩
  · rintro _ ⟨h', r, hh, hr, hj⟩
    exact ⟨r, h', hr, hh, join_comm hj⟩

/-- In §8.7 the body rule characterizes the whole semantic triple.
No finite support of the private precondition is required. -/
theorem section_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (heapSection F c) P Q ↔
      (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) := by
  have hb : Supports (↑s : Set A) (embed A (Heap A) One c) :=
    fun π hp => by rw [smul_embed, hs π hp]
  have hq : Supports (↑(t ∪ supp F) : Set A) (starPost Q (F.sat ())) := by
    rw [Finset.coe_union]
    exact supports_starPost ht (fun π hp => F.funSupports π hp ())
  exact (bracket_iff hf (heap_acts c) hb ht).trans (heap_embed_iff hs hq)

/-- Extract the body triple from the original semantic section triple,
including heaps with names hidden from the guard's support. Free is allowed. -/
theorem section_elim (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (h : (heapThreads A).Triple (heapSection F c) P Q) :
    (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) := by
  exact (section_iff hf hs ht).mp h

/-- Carry a whole heap-thread triple, including a precise variable-footprint
lock, into the RA thread machine. -/
theorem translate (l τ : A) (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (h : (heapThreads A).Triple (heapSection F c) P Q) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A)))
      (locked (El := One) (i := ()) (resource l F) l c τ) (pre τ P) (result Q) := by
  refine resource_thread l τ hf ht ⟨ha, section_elim hf hs ht h, ⟨s, hs⟩, ⟨t ∪ supp F, ?_⟩⟩
  rw [Finset.coe_union]
  exact supports_starPost ht (fun π hp => F.funSupports π hp ())

/-- Translate a local heap-section triple at any registered lock.
The result can be used directly with sequence, iteration and parallel. -/
theorem translate_registered {Srt L : Type} {El : Srt → Type} [∀ i, Nominal A (El i)]
    (g : Registry A L El) (i : L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (h : (heapThreads A).Triple (heapSection (heapFamily (g.inv i)) c) P Q) :
    (raLockM A (Val A) El).Thread (Registered g)
      (locked (g.family i) (g.key i) c τ) (pre τ P) (result Q) := by
  refine inside g i τ ht ⟨ha, section_elim (heapFamily_determinate _) hs ht h, ⟨s, hs⟩,
    ⟨t ∪ (g.inv i).s, ?_⟩⟩
  rw [Finset.coe_union]
  exact supports_starPost ht (supports_guard _)

end SSA.RALockTranslation.Proofs
