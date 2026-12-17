module

public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms

/-! Replay one successful run of Neel Krishnaswami's five heap actions
and four ghost instructions. Shared public pointers are allowed.
See NOTICES/KrishnaswamiSSA, pin 80df7eaef18731316a51ccf036a32b6eb662b033. -/

public section
namespace SSA.EntryRetractions.Proofs
open Nom Ref SSA.Std SepAlg Machine

variable {N X : Type} [DecidableEq N] [Infinite N] [Nominal N X]
    {P : Fam N X (Heap N)} {w w' u u' f : Heap N} {B : Finset N} {x : X}

private theorem rep {y : X} {p q : Heap N}
    (eq : Res.mk B (x, u) = Res.mk (supp (𝔸 := N) y \ (supp P ∪ supp w)) (y, q))
    (hp : p ∈ P.sat y) (dp : supp (𝔸 := N) p ⊆ supp w) (dq : supp (𝔸 := N) q ⊆ supp w)
    (sub : B ⊆ supp (x, u)) (d : Disjoint B (supp P ∪ supp w)) :
    u = q ∧ p ∈ P.sat x ∧ B = supp (𝔸 := N) x \ (supp P ∪ supp w) := by
  let F := supp (𝔸 := N) P ∪ supp w
  obtain ⟨π, e, hf, _, hb⟩ := Res.exists_perm_of_mk_eq eq.symm F Finset.sdiff_disjoint d
  obtain ⟨a, b⟩ := Prod.mk.inj e
  have fixed (z : Heap N) (ds : supp (𝔸 := N) z ⊆ supp w) : π • z = z :=
    smul_eq_of_fixes_supp (fun n hn => hf n (Finset.mem_union_right _ (ds hn)))
  have h := Fam.smul_mem (π := π) (fun n hn => hf n (Finset.mem_union_left _ hn)) hp
  rw [a, fixed p dp] at h
  rw [fixed q dq] at b
  subst u
  refine ⟨rfl, h, ?_⟩
  ext n
  rw [Finset.mem_sdiff]
  constructor
  · intro hn
    have no := Finset.disjoint_left.mp d hn
    have has := sub hn
    rw [supp_prod, Finset.mem_union] at has
    exact ⟨has.resolve_right (fun hv => no (Finset.mem_union_right _ (dq hv))), no⟩
  · rintro ⟨hy, no⟩
    rw [← a, mem_supp_smul] at hy
    have hy' : π⁻¹ n ∈ supp (𝔸 := N) (y, q) := by rw [supp_prod]; exact Finset.mem_union_left _ hy
    have no' : π⁻¹ n ∉ F := by
      intro k
      have e := hf _ k
      rw [FinPerm.apply_inv_self] at e
      exact no (e ▸ k)
    simpa using (hb _ hy').mp (Finset.mem_sdiff.mpr ⟨hy, no'⟩)

private theorem extra {s t : Finset N} (j : Join w f w')
    (d : Disjoint (s \ (t ∪ supp w)) (supp f)) :
    s \ (t ∪ supp w') = s \ (t ∪ supp w) := by
  rw [Heap.w1 _ _ _ j, ← Finset.union_assoc]
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Finset.disjoint_left.mp d
    (Finset.mem_sdiff.mpr ⟨h.1, by simpa using h.2⟩)⟩⟩

private theorem footprint {p q w : Heap N} (j : Join p q w) : supp (𝔸 := N) p ⊆ supp w := by
  rw [Heap.w1 _ _ _ j]; exact Finset.subset_union_left

private theorem exhale (h : Res.mk B (x, u) ∈ exhaleSet P w) (sub : B ⊆ supp (x, u))
    (d : Disjoint B (supp P ∪ supp w)) (df : Disjoint B (supp f))
    (j : Join w f w') (k : Join u f u') : Res.mk B (x, u') ∈ exhaleSet P w' := by
  obtain ⟨y, q, p, i, hp, e⟩ := h
  obtain ⟨rfl, g, rfl⟩ := rep e hp (footprint (join_comm i)) (footprint i) sub d
  obtain ⟨_, n, m⟩ := join_assoc (join_comm i) j
  rw [join_func n k] at m
  exact ⟨x, u', p, join_comm m, g, by rw [extra j df]⟩

private theorem observe (h : Res.mk B (x, u) ∈ observeSet P w) (sub : B ⊆ supp (x, u))
    (d : Disjoint B (supp P ∪ supp w)) (df : Disjoint B (supp f))
    (j : Join w f w') (k : Join u f u') : Res.mk B (x, u') ∈ observeSet P w' := by
  obtain ⟨y, q, p, i, hp, e⟩ := h
  obtain ⟨rfl, g, rfl⟩ := rep e hp (footprint (join_comm i)) (Finset.Subset.refl _) sub d
  obtain ⟨_, _, m⟩ := join_assoc (join_comm i) j
  exact ⟨x, _, p, join_comm m, g, by rw [extra j df, join_func j k]⟩

private theorem inhale (h : Res.mk B (x, u) ∈ inhaleSet P w) (sub : B ⊆ supp (x, u))
    (d : Disjoint B (supp w ∪ supp P)) (df : Disjoint B (supp f))
    (j : Join w f w') (k : Join u f u') : Res.mk B (x, u') ∈ inhaleSet P w' := by
  obtain ⟨p, hp, i, rfl⟩ := inhaleSet_mk Heap.w1 h sub d
  obtain ⟨_, n, m⟩ := join_assoc (join_comm i) k
  rw [join_func n j] at m
  refine ⟨x, p, u', hp, join_comm m, ?_, rfl⟩
  rw [Heap.w1 _ _ _ j, Finset.disjoint_union_right]
  exact ⟨d.mono_right Finset.subset_union_left, df⟩

private theorem allow {α : Type} {Z : Set α} {z : α} (h : z ∈ Z) :
    ∃ O, orFault Z = some O ∧ z ∈ O :=
  ⟨Z, ite_eq_right (Set.nonempty_iff_ne_empty.mp ⟨z, h⟩), h⟩

private theorem primitive (a : (asig N).Act)
    {O : Set (Res N ((asig N).Ret a.kind × Heap N))} {x : (asig N).Ret a.kind}
    (ok : (mach N).step a w = some O) (h : Res.mk B (x, u) ∈ O)
    (sub : B ⊆ supp (x, u)) (da : Disjoint B (supp a.arg)) (dw : Disjoint B (supp w))
    (df : Disjoint B (supp f)) (j : Join w f w') (k : Join u f u') :
    ∃ O', (mach N).step a w' = some O' ∧ Res.mk B (x, u') ∈ O' := by
  rw [← ActSig.supp_act] at da
  obtain ⟨_, o, i, e, g⟩ := (Std.localAct a).move (by rw [ok]; simp)
    (join_emp w) ok h sub da dw (join_emp u) j df
  exact ⟨o, e, join_func i k ▸ g⟩

private theorem act (a : (model N).sig.Act)
    {O : Set (Res N ((model N).sig.Ret a.kind × Heap N))} {x : (model N).sig.Ret a.kind}
    (ok : (model N).M.step a w = some O) (h : Res.mk B (x, u) ∈ O)
    (sub : B ⊆ supp (x, u)) (da : Disjoint B (supp a)) (dw : Disjoint B (supp w))
    (df : Disjoint B (supp f)) (j : Join w f w') (k : Join u f u') :
    ∃ O', (model N).M.step a w' = some O' ∧ Res.mk B (x, u') ∈ O' := by
  rw [ActSig.supp_act] at da
  obtain ⟨g, v⟩ := a
  cases g with
  | inl g => exact primitive ⟨g, v⟩ ok h sub da dw df j k
  | inr g =>
    cases g with
    | inhale s =>
      rw [← Option.some.inj ok] at h
      exact ⟨_, rfl, inhale h sub (Finset.disjoint_union_right.mpr ⟨dw, da⟩) df j k⟩
    | exhale s =>
      rw [← orFault_eq_some ok] at h
      exact allow (exhale h sub (Finset.disjoint_union_right.mpr ⟨da, dw⟩) df j k)
    | observe s =>
      rw [← orFault_eq_some ok] at h
      exact allow (observe h sub (Finset.disjoint_union_right.mpr ⟨da, dw⟩) df j k)
    | new =>
      rw [← Option.some.inj ok] at h
      obtain ⟨rfl, rfl, ne⟩ := newSet_mk h sub dw
      change N at x
      rw [join_func k j]
      refine ⟨_, rfl, x, ?_, rfl⟩
      rw [Heap.w1 _ _ _ j, Finset.mem_union, not_or]
      exact ⟨ne, Finset.disjoint_singleton_left.mp df⟩

variable {c c' : (model N).T X}

/-- A fixed successful step can be replayed beside any frame that fits at
both ends and does not mention the names it binds. -/
theorem frame_step (h : (model N).M.Step c w B c' u)
    (d : Disjoint B (supp f)) (j : Join w f w') (k : Join u f u') :
    (model N).M.Step c w' B c' u' := by
  obtain ⟨a, v, _, b, rfl, ok, mem, sub, ⟨s, hs, hd⟩, dw, rfl⟩ := h
  have da := hd.mono_right (supp_subset (Tree.supports_node_act hs))
  obtain ⟨O, e, g⟩ := act a ok mem sub da dw d j k
  refine ⟨a, v, O, b, rfl, e, g, ?_, ⟨s, hs, hd⟩, ?_, rfl⟩
  · rw [supp_prod, Heap.w1 _ _ _ k, ← Finset.union_assoc, ← supp_prod]
    exact sub.trans Finset.subset_union_left
  · rw [Heap.w1 _ _ _ j, Finset.disjoint_union_right]; exact ⟨dw, d⟩

/-- The finite set can contain just the keys in the intermediate heaps. Only the
names bound by the run must also be absent from stored pointers. -/
theorem frame_run (r : (model N).M.Exits c w B x u) :
    ∃ H : Finset N, ∀ f w' u', Disjoint H f.dom → Disjoint B (supp f) →
      Join w f w' → Join u f u' → (model N).M.Exits c w' B x u' := by
  induction r with
  | ret x w =>
    refine ⟨∅, fun f v u _ _ j k => ?_⟩
    rw [join_func k j]; exact .ret ..
  | @step c e p v q C E x h r ih =>
    obtain ⟨S, s⟩ := ih
    refine ⟨S ∪ v.dom, ?_⟩
    intro f w u dis d j k
    obtain ⟨ds, dv⟩ := Finset.disjoint_union_left.mp dis
    obtain ⟨dc, de⟩ := Finset.disjoint_union_left.mp d
    have i := Heap.join_iff.mpr ⟨dv, rfl⟩
    exact .step (frame_step h dc j i) (s _ _ _ ds de i k)

end SSA.EntryRetractions.Proofs
