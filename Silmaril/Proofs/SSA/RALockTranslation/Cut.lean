module

public import Silmaril.SSA.RALockTranslation.Cut.Defs

/-! Intermediate heap assertions in Neel Krishnaswami's §8.7
thread machine. See NOTICES/KrishnaswamiSSA for provenance. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {P : Set (Heap A)} {Q : Set (Y × Heap A)}
  {b : Tree (sourceSig A).R X} {k : X → Tree (sourceSig A).R Y}
  {s t u : Finset A}

theorem source_equivariant : (heapThreads A).Equivariant := by
  exact withTake_equivariant (withGhost_equivariant heap_equivariant)

/-- Even when a call can discover fresh names, the assertion at the
call site adds at most the support of the continuation and its post. -/
theorem supports_needed (hk : FunSupports (↑s : Set A) k) (hq : Supports (↑t : Set A) Q) :
    Supports (↑(s ∪ t) : Set A) (needed k Q) := by
  apply supports_set
  rintro π hp ⟨x, h⟩ H _ rfl g w j
  have eqk := hk π (fun a ha => hp a (Finset.mem_union_left _ ha)) x
  have fixQ : ∀ a ∈ t, π a = a := fun a ha => hp a (Finset.mem_union_right _ ha)
  change Join (π • h) g w at j
  have hj := NomSepAlg.join_smul π⁻¹ j
  rw [inv_smul_smul] at hj
  obtain ⟨nf, ex⟩ := H h rfl _ _ hj
  constructor
  · intro fault
    have hf := fault.smul source_equivariant π⁻¹
    change (heapThreads A).Faults (π⁻¹ • k (π • x)) _ at hf
    rw [← eqk, inv_smul_smul] at hf
    exact nf hf
  intro B y w' run
  have he := run.smul source_equivariant π⁻¹
  change (heapThreads A).Exits (π⁻¹ • k (π • x)) _ _ _ _ at he
  rw [← eqk, inv_smul_smul] at he
  obtain ⟨C, z, p, v, e, dis, avoid, split, mem⟩ := ex _ _ _ he
  have hr := NomSepAlg.join_smul π split
  rw [smul_inv_smul] at hr
  have ha := avoid.smul π
  rw [hq π fixQ] at ha
  refine ⟨C.map π.toEmbedding, π • z, π • p, π • v, ?_, ?_, ha, hr, hq.smul_mem fixQ mem⟩
  · have hres := congrArg (fun r : Res A (Y × Heap A) => π • r) e
    erw [← Prod.smul_mk, ← Res.smul_mk, smul_inv_smul, Res.smul_mk] at hres
    exact hres
  apply Finset.disjoint_left.mpr
  intro a hC hg
  exact Finset.disjoint_left.mp dis (FinPerm.mem_map.mp hC)
    (mem_supp_smul.mpr (by simpa using hg))

private theorem before_bind {D : Finset A} {h : Heap A}
    (hs : Supports (↑D : Set A) b) (hq : Supports (↑t : Set A) Q)
    (safe : (heapThreads A).Safe {emp} D (b.bind k) h (fun _ => Q)) :
    (heapThreads A).Safe {emp} D b h (fun _ => needed k Q) := by
  refine ⟨fun E v a => Supports (↑E : Set A) v ∧
    (heapThreads A).Safe {emp} E (v.bind k) a (fun _ => Q), ⟨hs, safe⟩, ?_⟩
  rintro E v a ⟨hv, H⟩
  refine ⟨hv, ?_, ?_⟩
  · rintro x rfl
    erw [Tree.ret_bind] at H
    exact Safe.triple₀ source_equivariant hq (by rintro _ rfl; exact ⟨_, H⟩)
  intro p ap g w hi hj hg
  constructor
  · rintro act κ rfl
    erw [Tree.bind_node] at H
    exact (H.unfold.2.2 p ap g w hi hj hg).1 _ _ rfl
  intro B N v' w' st hd
  have hs' := supports_mono (t := E ∪ supp w ∪ N)
    (Finset.union_subset_union_left Finset.subset_union_left) (st.supports hv)
  obtain ⟨act, κ, O, r, rfl, ho, hm, hb, _, hw, rfl, en⟩ := st
  erw [Tree.bind_node] at H
  let f : (sourceSig A).R act → Tree (sourceSig A).R Y := fun z => (κ z).bind k
  have st' : (heapThreads A).StepN (Tree.node act f) w B N (f r) w' :=
    ⟨act, f, O, r, rfl, ho, hm, hb, ⟨E, H.supports, hd⟩, hw, rfl, en⟩
  obtain ⟨z, p', zp, hi', hj', hg', H'⟩ := (H.unfold.2.2 p ap g w hi hj hg).2 _ _ _ _ st' hd
  exact ⟨z, p', zp, hi', hj', hg', hs', H'⟩

/-- Invert a whole sequential triple. The actions of the composite
must be admissible, so its triple entails stepwise safety. -/
theorem cut_iff (ha : Acts (TAct One (heapMachine A)) (b.bind k))
    (hb : Supports (↑u : Set A) b) (hk : FunSupports (↑s : Set A) k) (hq : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (b.bind k) P Q ↔ (heapThreads A).Triple b P (needed k Q) := by
  have hm := supports_needed hk hq
  constructor
  · intro H
    have hc := Tree.supports_bind hb hk
    rw [← Finset.coe_union] at hc
    let D := u ∪ s ∪ t
    refine Safe.triple₀ source_equivariant hm fun h hh => ⟨D, ?_⟩
    exact before_bind (supports_mono (Finset.subset_union_left.trans Finset.subset_union_left) hb)
      hq (H.safe Heap.w1 (fun _ he => TAct.persAct Heap.w1 he) ha hq
        (supports_mono Finset.subset_union_left hc) Finset.subset_union_right hh)
  intro H
  exact Triple.bind source_equivariant hb hm hq H fun x h hh => hh h rfl

theorem source_ret_iff (y : Y) (hq : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (Tree.ret y) P Q ↔ ∀ h ∈ P, (y, h) ∈ Q := by
  refine ⟨fun H h hh => ?_, Triple.ret hq⟩
  have hs : Supports (↑(supp y ∪ t) : Set A) (Tree.ret (R := (sourceSig A).R) y) := by
    intro π hp
    rw [Tree.smul_ret, supp_supports y π (fun a ha => hp a (Finset.mem_union_left _ ha))]
  exact (H.safe Heap.w1 (fun _ he => TAct.persAct Heap.w1 he) (Acts.ret _ _) hq hs
    Finset.subset_union_right hh).ret_mem

/-- The weakest preconditions of the full loop form a supported
invariant. Unfolding one round is exact even with silent back edges. -/
theorem feedback_iff {c : X → Tree (sourceSig A).R (Y ⊕ X)}
    (ha : ∀ x, Acts (TAct One (heapMachine A)) (c x)) (hk : FunSupports (↑s : Set A) c)
    (hq : Supports (↑t : Set A) Q) (x : X) :
    (heapThreads A).Triple (Tree.dagger c x) P Q ↔
      (heapThreads A).Triple (c x) P (sumPost Q (needed (Tree.dagger c) Q)) := by
  have acts := Acts.dagger ha x
  have eq : needed (Sum.elim Tree.ret (Tree.dagger c)) Q = sumPost Q (needed (Tree.dagger c) Q) := by
    ext ⟨y | z, h⟩
    · change (heapThreads A).Triple (Tree.ret y) {h} Q ↔ (y, h) ∈ Q
      rw [source_ret_iff y hq, Set.forall_mem_singleton]
    · rfl
  rw [Tree.dagger_fix] at acts
  rw [Tree.dagger_fix c x, cut_iff acts (hk.apply x) hk.resume hq, eq]

end SSA.RALockTranslation.Proofs
