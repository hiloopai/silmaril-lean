module

public import Silmaril.SSA.KrishnaswamiB387.RA.LawsTree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/LawsTree.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Code

variable {X Y : Type}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_ext {c c' : Code 𝔸 X} (hf : ∀ D V m, c.fault D V m ↔ c'.fault D V m)
    (he : ∀ D V m B x V' m', c.ends D V m B x V' m' ↔ c'.ends D V m B x V' m') : c = c' := by
  obtain ⟨f, e⟩ := c
  obtain ⟨f', e'⟩ := c'
  obtain rfl : f = f' := funext fun D => funext fun V => funext fun m => propext (hf D V m)
  obtain rfl : e = e' := funext fun D => funext fun V => funext fun m => funext fun B =>
    funext fun x => funext fun V' => funext fun m' => propext (he D V m B x V' m')
  rfl

theorem proof_bind_ret_map [Nominal 𝔸 X] (c : Code 𝔸 X) (f : X → Y) :
    (c.bind fun x => Code.ret (f x)) = c.map f := by
  refine proof_ext (fun D V m => ?_) fun D V m B y V' m' => ?_
  · constructor
    · rintro (h | ⟨_, _, _, _, _, h⟩)
      · exact h
      · exact h.elim
    · exact Or.inl
  · constructor
    · rintro ⟨B₁, B₂, x, V₁, m₁, he, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      exact ⟨x, by rw [Finset.union_empty]; exact he, rfl⟩
    · rintro ⟨x, he, rfl⟩
      exact ⟨B, ∅, x, V', m', he, ⟨rfl, rfl, rfl, rfl⟩, (Finset.union_empty B).symm⟩

theorem proof_bind_ret [Nominal 𝔸 X] (c : Code 𝔸 X) : (c.bind fun x => Code.ret x) = c := by
  refine proof_ext (fun D V m => ?_) fun D V m B y V' m' => ?_
  · constructor
    · rintro (h | ⟨_, _, _, _, _, h⟩)
      · exact h
      · exact h.elim
    · exact Or.inl
  · constructor
    · rintro ⟨B₁, B₂, x, V₁, m₁, he, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      rw [Finset.union_empty]
      exact he
    · intro he
      exact ⟨B, ∅, y, V', m', he, ⟨rfl, rfl, rfl, rfl⟩, (Finset.union_empty B).symm⟩

end Code

variable {Fml : Type} {X : Type}

theorem TEnds.proof_inv {D : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
    {m m' : Mem 𝔸} {B : Finset 𝔸} {x : X} (h : TEnds D V c m B x V' m') :
    (c = Tree.ret x ∧ B = ∅ ∧ V' = V ∧ m' = m) ∨
      ∃ (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k)
        (κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X)
        (B₁ B₂ : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸),
        c = Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ ∧
          (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B₁ (b, V₁) m₁ ∧ Disjoint B₁ D ∧
          TEnds (D ∪ supp (𝔸 := 𝔸) b) V₁ (κ b) m₁ B₂ x V' m' ∧ B = B₁ ∪ B₂ := by
  cases h with
  | ret => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | step hs hd ht => exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, hs, hd, ht, rfl⟩

theorem TFaults.proof_inv {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
    {m : Mem 𝔸} (h : TFaults D V c m) :
    ∃ (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k)
      (κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X),
      c = Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ ∧
        ((mach 𝔸).step ⟨k, (a, V)⟩ m = none ∨
          ∃ (B₁ : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸),
            (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B₁ (b, V₁) m₁ ∧ Disjoint B₁ D ∧
              TFaults (D ∪ supp (𝔸 := 𝔸) b) V₁ (κ b) m₁) := by
  cases h with
  | here h0 => exact ⟨_, _, _, rfl, Or.inl h0⟩
  | step hs hd hf => exact ⟨_, _, _, rfl, Or.inr ⟨_, _, _, _, hs, hd, hf⟩⟩

theorem proof_ofTree_ret (x : X) :
    Code.ofTree (Tree.ret x : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) = Code.ret x := by
  refine Code.proof_ext (fun D V m => ?_) fun D V m B x' V' m' => ?_
  · constructor
    · intro h
      obtain ⟨k, a, κ, e, -⟩ := TFaults.proof_inv h
      exact (Tree.ret_ne_node _ _ _ e).elim
    · exact False.elim
  · constructor
    · intro h
      rcases TEnds.proof_inv h with ⟨e, rfl, rfl, rfl⟩ | ⟨k, a, κ, _, _, _, _, _, e, -⟩
      · exact ⟨rfl, (Tree.ret_inj e).symm, rfl, rfl⟩
      · exact (Tree.ret_ne_node _ _ _ e).elim
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact TEnds.ret D V' x' m'

theorem proof_ofTree_node (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k)
    (κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) :
    Code.ofTree (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ) =
      (Code.act k a).bind fun b => Code.ofTree (κ b) := by
  refine Code.proof_ext (fun D V m => ?_) fun D V m B x V' m' => ?_
  · constructor
    · intro h
      obtain ⟨k', a', κ', e, h'⟩ := TFaults.proof_inv h
      obtain rfl : k = k' := Sum.inl.inj (Tree.node_kind_eq e)
      obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
      rcases h' with h0 | ⟨B₁, b, V₁, m₁, hs, hd, hf⟩
      · exact Or.inl h0
      · exact Or.inr ⟨B₁, b, V₁, m₁, ⟨hs, hd⟩, hf⟩
    · rintro (h0 | ⟨B₁, b, V₁, m₁, ⟨hs, hd⟩, hf⟩)
      · exact TFaults.here h0
      · exact TFaults.step hs hd hf
  · constructor
    · intro h
      rcases TEnds.proof_inv h with ⟨e, -⟩ | ⟨k', a', κ', B₁, B₂, b, V₁, m₁, e, hs, hd, ht, rfl⟩
      · exact (Tree.ret_ne_node _ _ _ e.symm).elim
      · obtain rfl : k = k' := Sum.inl.inj (Tree.node_kind_eq e)
        obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
        exact ⟨B₁, B₂, b, V₁, m₁, ⟨hs, hd⟩, ht, rfl⟩
    · rintro ⟨B₁, B₂, b, V₁, m₁, ⟨hs, hd⟩, ht, rfl⟩
      exact TEnds.step hs hd ht

section Safety

variable [Nominal 𝔸 Fml] [Nominal 𝔸 X] {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 (Mem 𝔸) Fml} {l : 𝔸}
  {w w' : Val 𝔸}
  {κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R (writeA Fml l w') → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}

theorem proof_supp_val_of_supports {v : Val 𝔸}
    {κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R (writeA Fml l v) → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
    (h : Supports (↑D : Set 𝔸) (Tree.node (writeA Fml l v) κ)) : supp (𝔸 := 𝔸) v ⊆ D := by
  have h2 : supp (𝔸 := 𝔸) (writeA Fml l v) ⊆ D := supp_subset (Tree.supports_node_act h)
  rw [ActSig.supp_act] at h2
  have h3 : supp (𝔸 := 𝔸) ((l, v) : 𝔸 × Val 𝔸) ⊆ D := h2
  rw [supp_prod] at h3
  exact Finset.subset_union_right.trans h3

theorem proof_supp_out_write {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) (b : PUnit) (t : ℕ)
    (ht : 0 < t) (v : Val 𝔸) (hv : supp (𝔸 := 𝔸) v ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    supp (𝔸 := 𝔸) (((b, V.set l t), wr m l t ht v V) : (PUnit × RA.View 𝔸) × Mem 𝔸) ⊆
      D ∪ supp m := by
  have hl : l ∈ supp (𝔸 := 𝔸) m := FMap.dom_subset_supp m (FMap.mem_dom_of_eq_some e)
  rw [supp_prod, supp_prod, Std.supp_punit, Finset.empty_union]
  refine Finset.union_subset (fun a ha => ?_) fun a ha => ?_
  · rcases Finset.mem_insert.1 (RA.View.supp_set_subset V l t ha) with rfl | ha
    · exact Finset.mem_union_right _ hl
    · exact Finset.mem_union_left _ (hV ha)
  · have h' := supp_wr_subset m l t ht v V ha
    simp only [Finset.mem_insert, Finset.mem_union] at h'
    rcases h' with rfl | h' | h' | h'
    · exact Finset.mem_union_right _ hl
    · exact Finset.mem_union_right _ h'
    · exact Finset.mem_union_left _ (hv h')
    · exact Finset.mem_union_left _ (hV h')

theorem proof_supp_part_subset_out (b : PUnit) (V' : RA.View 𝔸) {p' g m' : Mem 𝔸} (hj : Join p' g m') :
    supp (𝔸 := 𝔸) p' ⊆ supp (𝔸 := 𝔸) (((b, V'), m') : (PUnit × RA.View 𝔸) × Mem 𝔸) := by
  rw [supp_prod, mem_w1 _ _ _ hj]
  exact Finset.subset_union_left.trans Finset.subset_union_right

theorem proof_rSafeD_write_write_of_write {semR : RSem 𝔸 (Mem 𝔸) Fml} {Q : RPostQ 𝔸 (Mem 𝔸) Fml X}
    {Sp : RPostS 𝔸 (Mem 𝔸) Fml} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node (writeA Fml l w) fun _ => Tree.node (writeA Fml l w') κ))
    (hs : RSafeD (mach 𝔸) semR Q Sp D V (Tree.node (writeA Fml l w') κ) p) :
    RSafeD (mach 𝔸) semR Q Sp D V
      (Tree.node (writeA Fml l w) fun _ => Tree.node (writeA Fml l w') κ) p := by
  have hb := hs.unfold.base SEOpD16.write (l, w') κ rfl
  obtain ⟨h, e, hV⟩ := write_ne_none (hb emp p.1 (join_emp p.1)).1
  have hl : l ∈ p.1.dom := FMap.mem_dom_of_eq_some e
  refine RSafeD.fold (rSafeDF_base (S := Std.asigD16 𝔸) (k := SEOpD16.write) (v := (l, w)) hsup
    hs.supp_view fun g m hj => ?_)
  have em : m.val l = some ⟨h⟩ := FMap.excl_join_val_left hj e
  refine ⟨by rw [step_write em hV]; exact Option.some_ne_none _, fun B b V₁ m₁ hs₁ hd₁ => ?_⟩
  obtain ⟨-, rfl, t₁, ht₁, h1, h2, rfl, rfl⟩ := (write_ends (D := D) em).1 ⟨hs₁, hd₁⟩
  have hg : l ∉ g.dom := FMap.excl_not_mem_right hj hl
  refine ⟨wr p.1 l t₁ ht₁ w V, join_wr hj hg t₁ ht₁ w V, ?_⟩
  refine RSafeD.fold (rSafeDF_base (S := Std.asigD16 𝔸) (k := SEOpD16.write) (v := (l, w')) ?_ ?_
    fun g' m' hj' => ?_)
  · exact Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml (Std.asigD16 𝔸)) (k := .inl SEOpD16.write)
      hsup (Finset.subset_union_left.trans Finset.subset_union_left) (r := b) fun _ _ => rfl
  · exact (supp_view_subset_out (S := Std.asigD16 𝔸) (k := SEOpD16.write) b _ _).trans
      Finset.subset_union_right
  -- the frame `g'` of the second write is beside the part before the first
  have e₁ := wr_val_self p.1 l t₁ ht₁ w V
  have hg' : l ∉ g'.dom := FMap.excl_not_mem_right hj' (FMap.mem_dom_of_eq_some e₁)
  have hdis : Disjoint p.1.dom g'.dom :=
    Finset.disjoint_of_subset_left (Finset.subset_insert l p.1.dom) (FMap.excl_join_iff.1 hj').1
  have hj'' : Join p.1 g' (FMap.union p.1 g') := FMap.excl_join_union hdis
  obtain rfl : m' = wr (FMap.union p.1 g') l t₁ ht₁ w V :=
    join_func hj' (join_wr hj'' hg' t₁ ht₁ w V)
  have em'' : (FMap.union p.1 g').val l = some ⟨h⟩ := FMap.excl_join_val_left hj'' e
  have e₁' := wr_val_self (FMap.union p.1 g') l t₁ ht₁ w V
  have hV₁ : (Hist.one t₁ ht₁ (w, V.set l t₁)).firstTs ≤ (V.set l t₁).ts l := by
    rw [Hist.firstTs_one, RA.View.set_ts_self]
  refine ⟨by rw [step_write e₁' hV₁]; exact Option.some_ne_none _,
    fun B₂ b₂ V₂ m₂ hs₂ hd₂ => ?_⟩
  obtain ⟨-, rfl, t₂, ht₂, h3, -, rfl, rfl⟩ :=
    (write_ends (D := ∅) e₁').1 ⟨hs₂, Finset.disjoint_empty_right _⟩
  rw [RA.View.set_ts_self] at h3
  -- the one write at the second timestamp, beside `g'`
  obtain ⟨p', hjp, hr⟩ := (hb g' _ hj'').2 ∅ PUnit.unit (V.set l t₂)
    (wr (FMap.union p.1 g') l t₂ ht₂ w' V)
    ((write_ends (D := D) em'').2 ⟨hV, rfl, t₂, ht₂, by omega, by omega, rfl, rfl⟩).1
    (Finset.disjoint_empty_left _)
  rw [RA.View.set_set, wr_wr, wr_set]
  refine ⟨p', hjp, hr.weaken (Finset.union_subset_union_left fun a ha => ?_) hQ hSp⟩
  rcases Finset.mem_union.1 ha with ha | ha
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  · rw [mem_w1 _ _ _ hj''] at ha
    rcases Finset.mem_union.1 ha with ha | ha
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      rw [mem_w1 _ _ _ hj]
      exact Finset.mem_union_left _ ha
    · refine Finset.mem_union_right _ ?_
      rw [mem_w1 _ _ _ (join_wr hj'' hg' t₁ ht₁ w V)]
      exact Finset.mem_union_right _ ha

variable {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)} {Q : Finset 𝔸 → Set (X × Part 𝔸 (Heap 𝔸) Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) Fml)}

theorem proof_rSafeD_write_of_write_write (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (hc : Cur V p.1)
    (hs : RSafeD (mach 𝔸) ((over 𝔸).semUp sem) ((over 𝔸).upQ Q) ((over 𝔸).upS Sp) D V
      (Tree.node (writeA Fml l w) fun _ => Tree.node (writeA Fml l w') κ) p) :
    RSafeD (mach 𝔸) ((over 𝔸).semUp sem) ((over 𝔸).upQ Q) ((over 𝔸).upS Sp) D V
      (Tree.node (writeA Fml l w') κ) p := by
  have hb := hs.unfold.base SEOpD16.write (l, w) (fun _ => Tree.node (writeA Fml l w') κ) rfl
  obtain ⟨h, e, hV⟩ := write_ne_none (hb emp p.1 (join_emp p.1)).1
  have hl : l ∈ p.1.dom := FMap.mem_dom_of_eq_some e
  have hsup : Supports (↑D : Set 𝔸) (Tree.node (writeA Fml l w') κ) :=
    Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml (Std.asigD16 𝔸)) (k := .inl SEOpD16.write)
      hs.supports subset_rfl (r := PUnit.unit) fun _ _ => rfl
  have hw : supp (𝔸 := 𝔸) w ⊆ D := proof_supp_val_of_supports hs.supports
  have hw' : supp (𝔸 := 𝔸) w' ⊆ D := proof_supp_val_of_supports hsup
  have hVD := hs.supp_view
  refine RSafeD.fold (rSafeDF_base (S := Std.asigD16 𝔸) (k := SEOpD16.write) (v := (l, w')) hsup hVD
    fun g m hj => ?_)
  have em : m.val l = some ⟨h⟩ := FMap.excl_join_val_left hj e
  refine ⟨by rw [step_write em hV]; exact Option.some_ne_none _, fun B b V' m' hs' hd' => ?_⟩
  obtain ⟨-, rfl, t, ht, h1, h2, rfl, rfl⟩ := (write_ends (D := D) em).1 ⟨hs', hd'⟩
  have hg : l ∉ g.dom := FMap.excl_not_mem_right hj hl
  -- the two writes at `t` and `t + 1`, beside the same frame
  obtain ⟨p₁, hj₁, hr₁⟩ := (hb g m hj).2 ∅ PUnit.unit (V.set l t) (wr m l t ht w V)
    ((write_ends (D := D) em).2 ⟨hV, rfl, t, ht, h1, h2, rfl, rfl⟩).1
    (Finset.disjoint_empty_left _)
  obtain rfl := join_cancel hj₁ (join_wr hj hg t ht w V)
  have hb₁ := hr₁.unfold.base SEOpD16.write (l, w') κ rfl
  have e₁ := wr_val_self m l t ht w V
  obtain ⟨p₂, hj₂, hr₂⟩ := (hb₁ g _ (join_wr hj hg t ht w V)).2 ∅ PUnit.unit
    ((V.set l t).set l (t + 1))
    (wr (wr m l t ht w V) l (t + 1) (Nat.succ_pos t) w' (V.set l t))
    ((write_ends (D := D) e₁).2 ⟨by rw [Hist.firstTs_one, RA.View.set_ts_self], rfl, t + 1,
      Nat.succ_pos t, by rw [RA.View.set_ts_self]; omega, by rw [Hist.lastTs_one]; omega,
      rfl, rfl⟩).1 (Finset.disjoint_empty_left _)
  rw [wr_wr, wr_set] at hj₂ hr₂
  rw [RA.View.set_set] at hr₂
  obtain rfl := join_cancel hj₂ (join_wr hj hg (t + 1) (Nat.succ_pos t) w' V)
  refine ⟨wr p.1 l t ht w' V, join_wr hj hg t ht w' V, ?_⟩
  -- the names known at the two ends
  have o₁ := proof_supp_out_write (D := D) (V := V) em PUnit.unit t ht w hw hVD
  have o₂ := proof_supp_out_write (D := D) (V := V) em PUnit.unit (t + 1) (Nat.succ_pos t) w' hw' hVD
  have o₃ := proof_supp_out_write (D := D) (V := V) em PUnit.unit t ht w' hw' hVD
  have hsub₁ : supp (𝔸 := 𝔸) (wr m l t ht w V) ⊆ D ∪ supp m := by
    refine Finset.Subset.trans ?_ o₁
    rw [supp_prod]
    exact Finset.subset_union_right
  -- through the SC model
  have hcur₂ : Cur (V.set l (t + 1)) (wr p.1 l (t + 1) (Nat.succ_pos t) w' V) :=
    hc.wr (by omega) (Nat.succ_pos t) w'
  have hcur' : Cur (V.set l t) (wr p.1 l t ht w' V) := hc.wr (by omega) ht w'
  have hsc := (std_rSafeD_iff hQ hSp (p := (wr p.1 l (t + 1) (Nat.succ_pos t) w' V, p.2)) hcur₂
    ((supp_view_subset_out (S := Std.asigD16 𝔸) (k := SEOpD16.write) PUnit.unit _ _).trans
      Finset.subset_union_right)
    ((proof_supp_part_subset_out PUnit.unit _
      (join_wr hj hg (t + 1) (Nat.succ_pos t) w' V)).trans Finset.subset_union_right)).1 hr₂
  have ee : (over 𝔸).eraseP ((wr p.1 l (t + 1) (Nat.succ_pos t) w' V, p.2) : Part 𝔸 (Mem 𝔸) Fml) =
      (over 𝔸).eraseP ((wr p.1 l t ht w' V, p.2) : Part 𝔸 (Mem 𝔸) Fml) := by
    show ((erase (wr p.1 l (t + 1) (Nat.succ_pos t) w' V), p.2) : Part 𝔸 (Heap 𝔸) Fml) =
      (erase (wr p.1 l t ht w' V), p.2)
    rw [erase_wr, erase_wr]
  rw [ee] at hsc
  refine (std_rSafeD_iff hQ hSp (p := (wr p.1 l t ht w' V, p.2)) hcur'
    ((supp_view_subset_out (S := Std.asigD16 𝔸) (k := SEOpD16.write) b _ _).trans
      Finset.subset_union_right)
    ((proof_supp_part_subset_out b _ (join_wr hj hg t ht w' V)).trans Finset.subset_union_right)).2
    (hsc.weaken ?_ hQ hSp)
  refine Finset.Subset.trans (Finset.union_subset (Finset.union_subset (Finset.union_subset
    subset_rfl o₁) hsub₁) o₂) ?_
  exact Finset.subset_union_left

end Safety

end RAV

end SSA
