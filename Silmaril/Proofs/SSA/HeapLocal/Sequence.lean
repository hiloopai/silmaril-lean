module

public import Silmaril.SSA.HeapLocal.Sequence.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A U V W : Type} [DecidableEq A] [Infinite A] [Nominal A U] [Nominal A V] [Nominal A W]

theorem seq_ok {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {c : Global A U} {d : Global A V} {B D s : Finset A} {u v w : Heap A} {x : U} {y : V}
    (hs : FunSupports (↑s : Set A) d.val) (hb : Disjoint B s) (hd : Disjoint D (supp x))
    (ex : c.val u = Out.ok B (v, x)) (ey : d.val v = Out.ok D (w, y)) :
    (seq c d t ht).val u = Out.ok (B ∪ D) (w, t x y) := by
  change Out.bind (c.val u) (next d t) = _
  rw [ex, Out.bind_ok (next_support ht hs) hb, next, ey,
    Out.bind_ok (collect_support ht x) hd, collect, Out.hide_ok, Finset.union_empty, Out.hide_ok]

variable {X Y : Obj A} {b : Bool}

private theorem forgetPair_smul (π : FinPerm A) (w : Heap A × tensor X Y) :
    π • forgetPair w = forgetPair (π • w) := by
  rw [forgetPair, Out.smul_ok, Finset.map_empty]; rfl

private theorem union_support (h g : Heap A) :
    supp (𝔸 := A) (h.union g) ⊆ supp h ∪ supp g := by
  rw [← supp_prod]
  exact supp_map_subset (fun z : Heap A × Heap A => z.1.union z.2)
    (fun π p => (Heap.smul_union π p.1 p.2).symm) (h, g)

omit [Infinite A] in
private theorem shuffle {u v : Heap A} (h : Disjoint u.dom v.dom) (w : Heap A) :
    u.union (v.union w) = v.union (u.union w) := by
  rw [← Heap.union_assoc, Heap.union_comm h, Heap.union_assoc]

private theorem seq_local {t : X → Y → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {c : Global A X} {d : Global A Y} {a : T b X} {r : T b Y} (hc : Realises c a) (hd : Realises d r)
    {B D : Finset A} {x : X} {y : Y} (ex : a.run = Out.ok B x) (ey : r.run = Out.ok D y)
    {g : Heap A} (h : Disjoint a.heap.dom r.heap.dom) (hg : Disjoint (a.heap.dom ∪ r.heap.dom) g.dom)
    (hb : Disjoint B (supp r.heap)) (hb' : Disjoint B (supp g)) (hs : Disjoint B d.property.choose)
    (hx : Disjoint D (supp x)) (hy : Disjoint D (supp g)) :
    (seq c d t ht).val ((a.heap.union r.heap).union g) =
      Out.ok (B ∪ D) (((Y.fp y).union (X.fp x)).union g, t x y) := by
  obtain ⟨ha, hr⟩ := Finset.disjoint_union_left.mp hg
  have h₁ := hc (r.heap.union g) (Finset.disjoint_union_right.mpr ⟨h, ha⟩)
  have hu := (Finset.disjoint_union_right.mpr ⟨hb, hb'⟩).mono_right (union_support _ _)
  rw [ex, frame_ok x _ hu, ← Heap.union_assoc] at h₁
  have hf := fresh_sep h.symm ex (hb.mono_right (Heap.dom_subset_supp _))
  have h₂ := hd ((X.fp x).union g) (Finset.disjoint_union_right.mpr ⟨hf, hr⟩)
  have hv := (Finset.disjoint_union_right.mpr ⟨hx.mono_right (fp_support x), hy⟩)
    |>.mono_right (union_support _ _)
  rw [ey, frame_ok y _ hv, shuffle hf, ← Heap.union_assoc (Y.fp y)] at h₂
  exact seq_ok ht d.property.choose_spec hs hx h₁ h₂

private theorem seq_bottom {t : X → Y → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {c : Global A X} {d : Global A Y} {a : T b X} {r : T b Y} (hc : Realises c a) (hd : Realises d r)
    {g : Heap A} (h : Disjoint a.heap.dom r.heap.dom) (hg : Disjoint (a.heap.dom ∪ r.heap.dom) g.dom)
    (e : a.run = Out.fail ∨ r.run = Out.fail) :
    (seq c d t ht).val ((a.heap.union r.heap).union g) = Out.fail := by
  obtain ⟨ha, hr⟩ := Finset.disjoint_union_left.mp hg
  change Out.bind (c.val _) (next d t) = _
  rw [Heap.union_assoc, hc _ (Finset.disjoint_union_right.mpr ⟨h, ha⟩)]
  rcases Out.fresh a.run (supp r.heap ∪ supp g ∪ d.property.choose) with e' | ⟨B, x, ex, hb⟩
  · rw [e', frame_fail, Out.fail_bind]
  · have ey := e.resolve_left (by rw [ex]; intro he; cases he)
    obtain ⟨hb, hs⟩ := Finset.disjoint_union_right.mp hb
    have hf := fresh_sep h.symm ex ((hb.mono_right Finset.subset_union_left).mono_right (Heap.dom_subset_supp _))
    rw [ex, frame_ok x _ (hb.mono_right (union_support _ _)),
      Out.bind_ok (next_support ht d.property.choose_spec) hs, next, shuffle hf.symm,
      hd _ (Finset.disjoint_union_right.mpr ⟨hf, hr⟩), ey, frame_fail, Out.fail_bind, Out.hide_fail]

/-- Both global orders produce exactly the framed parallel outcome on every extension. -/
theorem separate (p : tensor (T b X) (T b Y)) {c : Global A X} {d : Global A Y}
    (hc : Realises c p.fst) (hd : Realises d p.snd) (g : Heap A) (hg : Disjoint p.fp.dom g.dom) :
    (leftFirst c d).val (p.fp.union g) = framePair (parallel b X Y p).run g ∧
    (rightFirst c d).val (p.fp.union g) = framePair (parallel b X Y p).run g := by
  have h : Disjoint p.fst.heap.dom p.snd.heap.dom := p.join.1
  have hp : p.fp = p.fst.heap.union p.snd.heap := p.join.2
  rw [hp] at hg ⊢
  have hg' : Disjoint (p.snd.heap.dom ∪ p.fst.heap.dom) g.dom := by rw [Finset.union_comm]; exact hg
  have fail (e : p.fst.run = Out.fail ∨ p.snd.run = Out.fail) :
      (leftFirst c d).val ((p.fst.heap.union p.snd.heap).union g) = framePair (parallel b X Y p).run g ∧
      (rightFirst c d).val ((p.fst.heap.union p.snd.heap).union g) = framePair (parallel b X Y p).run g := by
    rw [(parallel_fail p e).1, framePair, frame_fail, Out.fail_bind]
    refine ⟨seq_bottom _ hc hd h hg e, ?_⟩
    rw [Heap.union_comm h]
    exact seq_bottom _ hd hc h.symm hg' e.symm
  rcases apart_runs p.fst p.snd (supp g ∪ c.property.choose ∪ d.property.choose)
    with e | e | ⟨B, x, D, y, ex, ey, hy, hx, hb, hd', hbs, hds⟩
  · exact fail (.inl e)
  · exact fail (.inr e)
  · simp only [Finset.disjoint_union_right] at hbs hds
    obtain ⟨he, hl, _⟩ := parallel_ok p ex ey hy hx hb hd'
    rw [hl, framePair, frame_ok _ g (Finset.disjoint_union_left.mpr ⟨hbs.1.1, hds.1.1⟩),
      Out.equivariant_bind_ok forgetPair_smul, forgetPair, Out.hide_ok, Finset.union_empty]
    change _ = Out.ok (B ∪ D) (((X.fp x).union (Y.fp y)).union g, (x, y)) ∧
      _ = Out.ok (B ∪ D) (((X.fp x).union (Y.fp y)).union g, (x, y))
    constructor
    · rw [Heap.union_comm he]
      exact seq_local _ hc hd ex ey h hg hb hbs.1.1 hbs.2 hx hds.1.1
    · rw [Heap.union_comm h, Finset.union_comm B D]
      exact seq_local _ hd hc ey ex h.symm hg' hd' hds.1.1 hds.1.2 hy hbs.1.1

theorem separate_total (p : tensor (T false X) (T false Y)) {c : Global A X} {d : Global A Y}
    (hc : Realises c p.fst) (hd : Realises d p.snd) (g : Heap A) (hg : Disjoint p.fp.dom g.dom) :
    (leftFirst c d).val (p.fp.union g) = (rightFirst c d).val (p.fp.union g) ∧
    (leftFirst c d).val (p.fp.union g) ≠ Out.fail := by
  obtain ⟨l, r⟩ := separate p hc hd g hg
  refine ⟨l.trans r.symm, ?_⟩
  rw [l]
  let a := parallel false X Y p
  change framePair a.run g ≠ _
  rcases Out.fresh a.run (supp g) with e | ⟨B, w, e, he⟩
  · cases failure_iff.mp (e ▸ a.valid)
  · rw [e, framePair, frame_ok w g he, Out.equivariant_bind_ok forgetPair_smul,
      forgetPair, Out.hide_ok]
    intro eq; cases eq

end Silmaril.SSA.HeapLocal.Proofs
