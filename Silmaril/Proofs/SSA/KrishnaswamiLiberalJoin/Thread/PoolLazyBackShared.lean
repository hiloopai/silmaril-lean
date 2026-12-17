module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackShared.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

omit [Infinite 𝔸] in
theorem proof_orElse_erase_map {α β : Type u} {m' mo : FMap 𝔸 β} {ms : FMap 𝔸 α} {f : α → β}
    {t : 𝔸}
    (h : ∀ a, m'.val a = (mo.val a).orElse fun _ => (ms.val a).map f) (ht : mo.val t = none) :
    ∀ a, (m'.erase t).val a = (mo.val a).orElse fun _ => ((ms.erase t).val a).map f := by
  intro a
  by_cases hat : a = t
  · subst hat
    rw [FMap.val_erase_self, FMap.val_erase_self, ht]
    rfl
  · rw [FMap.val_erase_of_ne _ hat, FMap.val_erase_of_ne _ hat]
    exact h a

omit [Infinite 𝔸] in
theorem proof_orElse_erase {β : Type u} {m' mo ms : FMap 𝔸 β} {t : 𝔸}
    (h : ∀ a, m'.val a = (mo.val a).orElse fun _ => ms.val a) (ht : mo.val t = none) :
    ∀ a, (m'.erase t).val a = (mo.val a).orElse fun _ => (ms.erase t).val a := by
  intro a
  by_cases hat : a = t
  · subst hat
    rw [FMap.val_erase_self, FMap.val_erase_self, ht]
    rfl
  · rw [FMap.val_erase_of_ne _ hat, FMap.val_erase_of_ne _ hat]
    exact h a

end

theorem FMap.proof_without_insert {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type*} (m : FMap 𝔸 β) {P : Finset 𝔸} {a : 𝔸} (ha : a ∈ P)
    (b : β) : (m.insert a b).without P = m.without P := by
  refine FMap.ext_val (funext fun x => ?_)
  simp only [FMap.without]
  by_cases hx : x ∈ P
  · simp [hx]
  · have : x ≠ a := fun e => hx (e ▸ ha)
    simp [hx, FMap.val_insert_of_ne _ this]

theorem FMap.proof_pick_val {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type*} (P : Finset 𝔸) (m₁ m₂ : FMap 𝔸 β) (a : 𝔸) :
    (FMap.pick P m₁ m₂).val a = if a ∈ P then m₁.val a else m₂.val a := rfl

theorem FMap.proof_without_of_disjoint {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type*} {m : FMap 𝔸 β} {P : Finset 𝔸}
    (h : Disjoint m.dom P) : m.without P = m :=
  FMap.ext_val (funext fun a => by
    show (if a ∈ P then none else m.val a) = m.val a
    by_cases ha : a ∈ P
    · rw [ite_eq_left ha, FMap.val_eq_none fun h' => Finset.disjoint_left.1 h h' ha]
    · rw [ite_eq_right ha])

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem FMap.proof_without_union {β : Type*} (m : FMap 𝔸 β) (A B : Finset 𝔸) :
    m.without (A ∪ B) = (m.without A).without B :=
  FMap.ext_val (funext fun a => by
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [FMap.without, hA, hB])

end

theorem FMap.proof_smul_val_fixed {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type*} [MulAction (FinPerm 𝔸) β] {ρ : FinPerm 𝔸} {n : 𝔸}
    (hn : ρ n = n) (m : FMap 𝔸 β) : (ρ • m).val n = (m.val n).map fun b => ρ • b := by
  have := FMap.smul_val_apply ρ m n
  rwa [hn] at this

theorem FMap.proof_supports_of_vals {𝔸 : Type u} [DecidableEq 𝔸]
    {β : Type*} [MulAction (FinPerm 𝔸) β] {m : FMap 𝔸 β}
    {X : Set 𝔸} (h : ∀ a b, m.val a = some b → a ∈ X ∧ Supports X b) : Supports X m := by
  intro π hπ
  refine FMap.ext_val (funext fun a => ?_)
  rw [FMap.smul_val]
  cases ha : m.val a with
  | none =>
    cases hb : m.val (π⁻¹ a) with
    | none => rfl
    | some b =>
      exfalso
      have e : π (π⁻¹ a) = π⁻¹ a := hπ _ (h _ _ hb).1
      rw [FinPerm.apply_inv_self] at e
      rw [← e, ha] at hb
      cases hb
  | some b =>
    have hX := h a b ha
    rw [FinPerm.inv_apply_of_fixes (hπ a hX.1), ha]
    simp only [Option.map_some, hX.2 π hπ]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

omit [NomSepAlg 𝔸 W] in
theorem proof_tkn_subset_supp_snd (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p.2 := by
  have e1 : supp (𝔸 := 𝔸) p.2 = supp p.2.1 ∪ supp p.2.2 := supp_prod p.2.1 p.2.2
  have e2 : supp (𝔸 := 𝔸) p.2.2 = supp p.2.2.1 ∪ supp p.2.2.2 := supp_prod p.2.2.1 p.2.2.2
  unfold tkn
  rw [e1, e2]
  refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
  · exact (FMap.dom_subset_supp _).trans Finset.subset_union_left
  · exact (FMap.dom_subset_supp _).trans (Finset.subset_union_left.trans Finset.subset_union_right)
  · exact (FMap.dom_subset_supp _).trans (Finset.subset_union_right.trans Finset.subset_union_right)

end

theorem proof_tkn_runTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    (a : 𝔸) (Q : Fml) : tkn (runTok W a Q) ⊆ {a} := by
  intro x hx
  simp [tkn, runTok] at hx
  simp [hx]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem proof_held_of_ojoin {c : LCell Fml} {y z : Option (LCell Fml)} (h : OJoin (some c) y z)
    (hc : c.held = true) : ∃ c', z = some c' ∧ c'.held = true := by
  cases y with
  | none => exact ⟨c, (OJoin.none_right_iff.1 h), hc⟩
  | some b =>
    obtain ⟨c', hj, e⟩ := OJoin.some_some_iff.1 h
    obtain ⟨-, -, -, -, h5⟩ := LCell.cjoin_iff.1 hj
    exact ⟨c', e, by rw [h5, hc, Bool.true_or]⟩

theorem proof_held_clash {c c' : LCell Fml} {z : Option (LCell Fml)} (h : OJoin (some c) (some c') z)
    (hc : c.held = true) (hc' : c'.held = true) : False := by
  obtain ⟨d, hj, -⟩ := OJoin.some_some_iff.1 h
  obtain ⟨-, -, -, h4, -⟩ := LCell.cjoin_iff.1 hj
  exact h4 ⟨hc, hc'⟩

end

theorem TokEq.proof_symm {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {m : 𝔸} {a b : Part 𝔸 W Fml} (h : TokEq m a b) : TokEq m b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem TokEq.proof_trans {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {m : 𝔸} {a b c : Part 𝔸 W Fml} (h : TokEq m a b) (h' : TokEq m b c) :
    TokEq m a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem proof_join_tokEq {a b c : Part 𝔸 W Fml} {m : 𝔸} (h : Join a b c) (hm : m ∉ tkn b) :
    TokEq m a c := by
  simp only [tkn, Finset.mem_union, not_or] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  exact ⟨(FMap.join_val_right_none h.2.1 (FMap.val_eq_none h1)).symm,
    (FMap.join_val_right_none h.2.2.1 (FMap.val_eq_none h2)).symm,
    (FMap.join_val_right_none h.2.2.2 (FMap.val_eq_none h3)).symm⟩

theorem proof_hdl_clash {a b : Excl Fml} {z : Option (Excl Fml)} (h : OJoin (some a) (some b) z) :
    False := by
  obtain ⟨d, hj, -⟩ := OJoin.some_some_iff.1 h
  exact Excl.not_cjoin hj

theorem proof_held_sub {a b : Part 𝔸 W Fml} {n : 𝔸} {c : LCell Fml} (h : Sub a b)
    (ha : a.2.2.1.val n = some c) (hc : c.held = true) :
    ∃ c', b.2.2.1.val n = some c' ∧ c'.held = true := by
  obtain ⟨r, hr⟩ := h
  have := cells_at (join_comm hr) n
  rw [ha] at this
  exact proof_held_of_ojoin this hc

theorem proof_hdl_sub' {a b : Part 𝔸 W Fml} {n : 𝔸} {e : Excl Fml} (h : Sub a b)
    (ha : a.2.1.val n = some e) : ∃ e', b.2.1.val n = some e' := by
  obtain ⟨r, hr⟩ := h
  have := FMap.join_iff.1 (part_join_iff.1 (join_comm hr)).2.1 n
  rw [ha] at this
  cases hb : b.2.1.val n with
  | none =>
    rw [hb] at this
    cases hr' : r.2.1.val n with
    | none => rw [hr'] at this; exact absurd this (by simp [OJoin])
    | some x => rw [hr'] at this; exact absurd this (by simp [OJoin])
  | some x => exact ⟨x, rfl⟩

theorem proof_hdl_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} (h : Join a b c) (ha : n ∈ a.2.1.dom)
    (hb : n ∈ b.2.1.dom) : False := by
  have h1 := FMap.join_iff.1 (part_join_iff.1 h).2.1 n
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
  obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 hb
  rw [hx, hy] at h1
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact Excl.not_cjoin hc

theorem proof_cell_full_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} {s : Bool} {R : Fml} (h : Join a b c)
    (ha : n ∈ a.2.2.1.dom) (hb : b.2.2.1.val n = some (LCell.full s R)) : False := by
  have h1 := cells_at h n
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
  rw [hx, hb] at h1
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact LCell.not_cjoin_full hc

theorem proof_tkn_mono {a c : Part 𝔸 W Fml} (h : Sub a c) : tkn a ⊆ tkn c := by
  obtain ⟨r, hr⟩ := h
  exact tkn_subset_of_join (join_comm hr)

theorem proof_tkn_join {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn c = tkn a ∪ tkn b := tk_join h

theorem proof_supp_tok_join {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c.2 = supp a.2 ∪ supp b.2 :=
  (prodAlg_W1 FMap.w1 (prodAlg_W1 FMap.w1 FMap.w1) : NomSepAlg.W1 𝔸 (Tok 𝔸 Fml)) _ _ _ h.2

theorem proof_supp_tok_left {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) a.2 ⊆ supp c.2 := by
  rw [proof_supp_tok_join h]; exact Finset.subset_union_left

theorem proof_hdls_at {a b c : Part 𝔸 W Fml} (h : Join a b c) (n : 𝔸) :
    OJoin (a.2.1.val n) (b.2.1.val n) (c.2.1.val n) :=
  FMap.join_iff.1 (part_join_iff.1 h).2.1 n

theorem proof_tkn_emp : tkn (emp : Part 𝔸 W Fml) = ∅ := by
  rw [part_emp]
  rfl

theorem proof_tkn_subset_supp (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p :=
  tk_subset_supp_part p

end

theorem proof_tkn_hdl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    (a : 𝔸) (φ : Fml) : tkn (hdl W a φ) = {a} := by
  simp [tkn, hdl]

theorem proof_tkn_cell {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    (ℓ : 𝔸) (c : LCell Fml) : tkn (cell W ℓ c) = {ℓ} := by
  simp [tkn, cell]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem proof_ojoin_held {a : LCell Fml} {y z : Option (LCell Fml)} (h : OJoin (some a) y z) :
    ∃ c, z = some c ∧ (a.held = true → c.held = true) := by
  cases y with
  | none => exact ⟨a, OJoin.none_right_iff.1 h, id⟩
  | some b =>
    obtain ⟨c, hc, rfl⟩ := OJoin.some_some_iff.1 h
    obtain ⟨-, -, -, -, h5⟩ := LCell.cjoin_iff.1 hc
    exact ⟨c, rfl, fun ha => by rw [h5, ha, Bool.true_or]⟩

theorem proof_cell_held_of_join {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) :
    ∃ c, p.2.2.1.val ℓ = some c ∧ (cl.held = true → c.held = true) := by
  have k := cells_at h ℓ
  have e : (cell W ℓ cl : Part 𝔸 W Fml).2.2.1.val ℓ = some cl := FMap.val_single_self ℓ cl
  rw [e] at k
  exact proof_ojoin_held (OJoin.comm k)

theorem proof_supp_snd_subset (p : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) p.2 ⊆ supp p := by
  have h := supp_prod (𝔸 := 𝔸) p.1 p.2
  rw [Prod.mk.eta] at h
  rw [h]
  exact Finset.subset_union_right

theorem proof_stripTok_join {P : Finset 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    Join (stripTok P a) (stripTok P b) (stripTok P c) := by
  obtain ⟨h0, h1, h2, h3⟩ := part_join_iff.1 h
  exact part_join_iff.2 ⟨h0, FMap.join_without h1 P, FMap.join_without h2 P, FMap.join_without h3 P⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_stripTok_eq_of_disjoint {P : Finset 𝔸} {p : Part 𝔸 W Fml} (h : Disjoint (tkn p) P) :
    stripTok P p = p := by
  obtain ⟨w, m₁, m₂, m₃⟩ := p
  have key : ∀ {β : Type u} (m : FMap 𝔸 β), Disjoint m.dom P → m.without P = m := by
    intro β m hm
    refine FMap.ext_val (funext fun a => ?_)
    show (if a ∈ P then none else m.val a) = m.val a
    by_cases ha : a ∈ P
    · rw [ite_eq_left ha, FMap.val_eq_none fun h' => Finset.disjoint_left.1 hm h' ha]
    · rw [ite_eq_right ha]
  simp only [tkn, Finset.disjoint_union_left] at h
  simp only [stripTok, key m₁ h.1.1, key m₂ h.1.2, key m₃ h.2]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_stripTok_erase_run {P : Finset 𝔸} {t : 𝔸} (ht : t ∈ P) (g : Part 𝔸 W Fml) :
    stripTok P ((g.1, g.2.1, g.2.2.1, g.2.2.2.erase t) : Part 𝔸 W Fml) = stripTok P g := by
  simp only [stripTok]
  congr 1
  congr 1
  congr 1
  refine FMap.ext_val (funext fun a => ?_)
  show (if a ∈ P then none else (g.2.2.2.erase t).val a) = (if a ∈ P then none else g.2.2.2.val a)
  by_cases ha : a ∈ P
  · rw [ite_eq_left ha, ite_eq_left ha]
  · have hat : a ≠ t := fun e => ha (e ▸ ht)
    rw [ite_eq_right ha, ite_eq_right ha, FMap.val_erase_of_ne _ hat]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_stripTok_run_of {P : Finset 𝔸} {t : 𝔸} (ht : t ∉ P) (g : Part 𝔸 W Fml) :
    (stripTok P g).2.2.2.val t = g.2.2.2.val t := by
  show (if t ∈ P then none else g.2.2.2.val t) = _
  rw [ite_eq_right ht]

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_stripTok_runTok {P : Finset 𝔸} {t : 𝔸} (ht : t ∉ P) (Q : Fml) :
    stripTok P (runTok W t Q) = runTok W t Q :=
  proof_stripTok_eq_of_disjoint (Finset.disjoint_left.2 fun a ha haP => by
    simp only [tkn, runTok, FMap.dom_empty, FMap.dom_single, Finset.empty_union,
      Finset.mem_singleton] at ha
    exact ht (ha ▸ haP))

theorem proof_stripTok_eq_of_join {y u z : Part 𝔸 W Fml} {A : Finset 𝔸} (h : Join y u z)
    (hu1 : u.1 = emp) (hu : tkn u ⊆ A) : stripTok A y = stripTok A z := by
  obtain ⟨h1, h2, h3, h4⟩ := part_join_iff.1 h
  have e1 : y.1 = z.1 := by
    rw [hu1] at h1
    exact join_func (join_emp y.1) h1
  have key : ∀ {β : Type u} [NomCell 𝔸 β] {m₁ m₂ m : FMap 𝔸 β}, Join m₁ m₂ m →
      m₂.dom ⊆ A →
      m₁.without A = m.without A := by
    intro β _ m₁ m₂ m hj hd
    refine FMap.ext_val (funext fun x => ?_)
    simp only [FMap.without]
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ite_false]
      have h0 : m₂.val x = none := FMap.not_mem_dom_iff.1 fun h => hx (hd h)
      have := FMap.join_iff.1 hj x
      rw [h0] at this
      exact (OJoin.none_right_iff.1 this).symm
  have hu' : u.2.1.dom ⊆ A ∧ u.2.2.1.dom ⊆ A ∧ u.2.2.2.dom ⊆ A := by
    refine ⟨fun x hx => hu ?_, fun x hx => hu ?_, fun x hx => hu ?_⟩ <;> simp [tkn, hx]
  simp only [stripTok, e1, key h2 hu'.1, key h3 hu'.2.1, key h4 hu'.2.2]

end

theorem proof_stripTok_mono {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {y z : Part 𝔸 W Fml} {A P : Finset 𝔸} (h : stripTok A y = stripTok A z)
    (hAP : A ⊆ P) : stripTok P y = stripTok P z := by
  have key : ∀ {β : Type u} {m m' : FMap 𝔸 β}, m.without A = m'.without A →
      m.without P = m'.without P := by
    intro β m m' e
    refine FMap.ext_val (funext fun x => ?_)
    simp only [FMap.without]
    by_cases hx : x ∈ P
    · simp [hx]
    · have hxA : x ∉ A := fun h => hx (hAP h)
      have := congrArg (fun m : FMap 𝔸 β => m.val x) e
      simp only [FMap.without, hxA, ite_false] at this
      simp [hx, this]
  simp only [stripTok, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, key h.2.1, key h.2.2.1, key h.2.2.2⟩

theorem proof_stripTok_union_fresh {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
    {g : Part 𝔸 W Fml} {P B : Finset 𝔸} (h : Disjoint (tkn g) B) :
    stripTok (P ∪ B) g = stripTok P g := by
  have key : ∀ {β : Type u} {m : FMap 𝔸 β}, m.dom ⊆ tkn g → m.without (P ∪ B) = m.without P := by
    intro β m hm
    refine FMap.ext_val (funext fun x => ?_)
    simp only [FMap.without, Finset.mem_union]
    by_cases hx : x ∈ P
    · simp [hx]
    · by_cases hb : x ∈ B
      · have : x ∉ m.dom := fun e => Finset.disjoint_left.1 h (hm e) hb
        simp [hx, hb, FMap.val_eq_none this]
      · simp [hx, hb]
  simp only [stripTok]
  rw [key (m := g.2.1) (by intro x hx; simp [tkn, hx]),
    key (m := g.2.2.1) (by intro x hx; simp [tkn, hx]),
    key (m := g.2.2.2) (by intro x hx; simp [tkn, hx])]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem proof_join_4 {L : Type*} [SepAlg L] {a b c d ab cd z : L} (h1 : Join a b ab) (h2 : Join c d cd)
    (h3 : Join ab cd z) : ∃ ac bd, Join a c ac ∧ Join b d bd ∧ Join ac bd z := by
  obtain ⟨bcd, hbcd, h4⟩ := join_assoc h1 h3
  obtain ⟨bd, hbd, h5⟩ := join_assoc' hbcd (join_comm h2)
  obtain ⟨ac, hac, h6⟩ := join_assoc' h4 (join_comm h5)
  exact ⟨ac, bd, hac, hbd, h6⟩

theorem proof_snd_join_eq {a a' b c c' : Part 𝔸 W Fml} (h : Join a b c) (h' : Join a' b c')
    (e : a.2 = a'.2) : c.2 = c'.2 := by
  obtain ⟨-, h1, h2, h3⟩ := part_join_iff.1 h
  obtain ⟨-, h1', h2', h3'⟩ := part_join_iff.1 h'
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := a'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  simp only at h1 h2 h3 h1' h2' h3'
  exact Prod.ext (join_func h1 h1') (Prod.ext (join_func h2 h2') (join_func h3 h3'))

theorem TAct.proof_strip {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {P : Finset 𝔸}
    (h : TAct sem T p l T' p') (hn : (Lbl.ent l) ∉ P) (hg : Disjoint (tkn (Lbl.gv l)) P) :
    TAct sem T (stripTok P p) l T' (stripTok P p') := by
  have hc : ∀ c : LCell Fml, stripTok P (cell W (Lbl.ent l) c) = cell W (Lbl.ent l) c := fun c =>
    proof_stripTok_eq_of_disjoint (Finset.disjoint_of_subset_left (proof_tkn_cell _ _).subset
      (Finset.disjoint_singleton_left.2 hn))
  have hh : ∀ Q : Fml, stripTok P (hdl W (Lbl.ent l) Q) = hdl W (Lbl.ent l) Q := fun Q =>
    proof_stripTok_eq_of_disjoint (Finset.disjoint_of_subset_left (proof_tkn_hdl _ _).subset
      (Finset.disjoint_singleton_left.2 hn))
  have hq := proof_stripTok_eq_of_disjoint hg
  cases h with
  | fork a Q ha hj =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have := proof_stripTok_join (P := P) hj
    rw [hh] at this
    exact .fork a Q ha this
  | stop a Q pq ha hpq hj =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have := proof_stripTok_join (P := P) hj
    rw [hq] at this
    exact .stop a Q pq ha hpq this
  | join a Q pq hj ha hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := proof_stripTok_join (P := P) hj
    have h2 := proof_stripTok_join (P := P) hj'
    rw [hh] at h1
    rw [hq] at h2
    exact .join a Q pq h1 ha h2
  | detach a Q e hj hQ ha he =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := proof_stripTok_join (P := P) hj
    rw [hh] at h1
    exact .detach a Q e h1 hQ ha he
  | newlock ℓ R pR hP hl hpR hj hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := proof_stripTok_join (P := P) hj
    have h2 := proof_stripTok_join (P := P) hj'
    rw [hq] at h1
    rw [hc] at h2
    exact .newlock ℓ R pR hP hl hpR h1 h2
  | acquire ℓ cl r hh' hj hl hj₁ hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := proof_stripTok_join (P := P) hj
    have h2 := proof_stripTok_join (P := P) hj₁
    have h3 := proof_stripTok_join (P := P) hj'
    rw [hc] at h1 h2
    rw [hq] at h3
    exact .acquire ℓ cl r hh' h1 hl h2 h3
  | release ℓ cl pR hh' hj hl hpR hj₀ hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := proof_stripTok_join (P := P) hj
    have h2 := proof_stripTok_join (P := P) hj₀
    have h3 := proof_stripTok_join (P := P) hj'
    rw [hc] at h1 h3
    rw [hq] at h2
    exact .release ℓ cl pR hh' h1 hl hpR h2 h3
  | destroy ℓ R r hj hl hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := proof_stripTok_join (P := P) hj
    have h2 := proof_stripTok_join (P := P) hj'
    rw [hc] at h1
    rw [hq] at h2
    exact .destroy ℓ R r h1 hl h2

theorem proof_unstrip_join {a b c X : Part 𝔸 W Fml} {P : Finset 𝔸}
    (h : Join (stripTok P a) (stripTok P b) c)
    (hX : ∀ m ∈ P, OJoin (a.2.1.val m) (b.2.1.val m) (X.2.1.val m) ∧
      OJoin (a.2.2.1.val m) (b.2.2.1.val m) (X.2.2.1.val m) ∧
      OJoin (a.2.2.2.val m) (b.2.2.2.val m) (X.2.2.2.val m)) :
    ∃ c', Join a b c' ∧ stripTok P c' = c := by
  refine ⟨(c.1, FMap.pick P X.2.1 c.2.1, FMap.pick P X.2.2.1 c.2.2.1, FMap.pick P X.2.2.2 c.2.2.2),
    ⟨h.1, fun m => ?_, fun m => ?_, fun m => ?_⟩, ?_⟩
  · by_cases hm : m ∈ P
    · rw [FMap.proof_pick_val, ite_eq_left hm]; exact (hX m hm).1
    · have := h.2.1 m
      simp only [stripTok, FMap.without, hm, ite_false] at this
      rw [FMap.proof_pick_val, ite_eq_right hm]; exact this
  · by_cases hm : m ∈ P
    · rw [FMap.proof_pick_val, ite_eq_left hm]; exact (hX m hm).2.1
    · have := h.2.2.1 m
      simp only [stripTok, FMap.without, hm, ite_false] at this
      rw [FMap.proof_pick_val, ite_eq_right hm]; exact this
  · by_cases hm : m ∈ P
    · rw [FMap.proof_pick_val, ite_eq_left hm]; exact (hX m hm).2.2
    · have := h.2.2.2 m
      simp only [stripTok, FMap.without, hm, ite_false] at this
      rw [FMap.proof_pick_val, ite_eq_right hm]; exact this
  · have key : ∀ {β : Type u} [NomCell 𝔸 β] (m₀ m₁ m₂ m₃ : FMap 𝔸 β),
        Join (m₁.without P) (m₂.without P) m₃ → (FMap.pick P m₀ m₃).without P = m₃ := by
      intro β _ m₀ m₁ m₂ m₃ hj
      refine FMap.ext_val (funext fun x => ?_)
      show (if x ∈ P then none else (if x ∈ P then m₀.val x else m₃.val x)) = m₃.val x
      by_cases hx : x ∈ P
      · rw [ite_eq_left hx]
        have := FMap.join_iff.1 hj x
        simp only [FMap.without, hx, ite_true] at this
        exact (OJoin.none_left_iff.1 this).symm
      · rw [ite_eq_right hx, ite_eq_right hx]
    obtain ⟨c1, c2, c3, c4⟩ := c
    simp only [stripTok]
    rw [key _ a.2.1 b.2.1 c2 h.2.1, key _ a.2.2.1 b.2.2.1 c3 h.2.2.1,
      key _ a.2.2.2 b.2.2.2 c4 h.2.2.2]

end

theorem proof_stripTok_of_disjoint {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
    {q : Part 𝔸 W Fml} {P : Finset 𝔸} (h : Disjoint (tkn q) P) :
    stripTok P q = q := by
  obtain ⟨w, t₁, t₂, t₃⟩ := q
  simp only [tkn, Finset.disjoint_union_left] at h
  simp only [stripTok, FMap.proof_without_of_disjoint h.1.1, FMap.proof_without_of_disjoint h.1.2,
    FMap.proof_without_of_disjoint h.2]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_stripTok_union (A B : Finset 𝔸) (g : Part 𝔸 W Fml) :
    stripTok (A ∪ B) g = stripTok B (stripTok A g) := by
  simp only [stripTok, FMap.proof_without_union]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_old_tok_none {Q₀ : Type u} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q₀)} {g z gE : Part 𝔸 W Fml} {t : 𝔸} {Q : Fml}
    (hfit : FitsAt sem σ g z) (hg : g.2 = x.shown.2)
    (hprod : BigJoin (x.pool.part (stripTok x.env.priv x.env.prod)) x.pool.slots x.prod)
    (hlib : BigJoin (x.env.pool.part gE) x.env.pool.slots x.env.prod)
    (htok : σ.tok.val t = some Q) (h1 : t ∉ x.env.priv) (h2 : t ∉ x.priv) :
    x.env.pool.tok.val t = none := by
  cases hQ : x.env.pool.tok.val t with
  | none => rfl
  | some Q' =>
    exfalso
    have a1 := Cfg.tok_whole hlib hQ
    have a2 : (stripTok x.env.priv x.env.prod).2.2.2.val t = some ⟨Q'⟩ := by
      rw [proof_stripTok_run_of h1]; exact a1
    have a3 := Cfg.env_whole hprod a2
    have a4 : g.2.2.2.val t = some ⟨Q'⟩ := by
      have e : g.2.2.2 = x.shown.2.2.2 := congrArg (fun u => u.2.2) hg
      rw [e]
      show (stripTok x.priv x.prod).2.2.2.val t = _
      rw [proof_stripTok_run_of h2]; exact a3
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hfit.prod
    obtain ⟨R', -, hR'⟩ := hR.take
      (Finset.mem_erase.2 ⟨by simp, Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htok)⟩)
    rw [Cfg.part_tok_of htok] at hR'
    have a5 : R.2.2.2.val t = some ⟨Q⟩ := runTok_sub ⟨R', join_comm hR'⟩
    exact Finset.disjoint_left.1 (FMap.join_excl_disjoint (part_join_iff.1 hgR).2.2.2)
      (FMap.mem_dom_of_eq_some a4) (FMap.mem_dom_of_eq_some a5)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem Cfg.proof_prod_stop_own {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part g) σ₂.slots P) (ht : σ₂.pool.val t = some (c, p))
    (hth : σ₂.th.val t = some (Q, .running)) (htok : σ₂.tok.val t = some Q) :
    BigJoin ((((σ₂.withTbl (σ₂.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).part g)
      (((σ₂.withTbl (σ₂.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).slots
      ((P.1, P.2.1, P.2.2.1, P.2.2.2.erase t) : Part 𝔸 W Fml) := by
  have hts : Slot.thr t ∈ σ₂.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  have hjs : Slot.ent t ∈ σ₂.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hth)
  obtain ⟨E, hE, hpE⟩ := hP.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hjs⟩)
  rw [Cfg.part_ent_of hth] at hje
  obtain rfl : E = e := join_func hje (join_comm (join_emp e))
  have h1 : BigJoin (Function.update (Function.update (σ₂.part g) (.ent t) p) (.thr t) emp)
      σ₂.slots P :=
    BigJoin.keep2 hts hjs (by simp) he hpE (join_comm (join_emp P))
  have hts' : Slot.thr t ∈ (σ₂.withTbl (σ₂.toTbl.thIns t (Q, .stopped p))).slots :=
    Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  have hz₁ : BigJoin (((σ₂.withTbl (σ₂.toTbl.thIns t (Q, .stopped p))).dropThr t).part g)
      ((σ₂.withTbl (σ₂.toTbl.thIns t (Q, .stopped p))).dropThr t).slots P := by
    rw [Cfg.part_dropThr, Cfg.slots_dropThr]
    refine BigJoin.erase_emp hts' (Function.update_self _ _ _) ?_
    rw [Cfg.part_thIns, Cfg.slots_thIns, Finset.insert_eq_of_mem hjs]
    exact h1
  obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok t hz₁
  rw [Cfg.tokPart_of (σ := (σ₂.withTbl (σ₂.toTbl.thIns t (Q, .stopped p))).dropThr t) htok] at hjr
  obtain rfl := join_runTok_eq hjr
  exact hr

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem Cfg.proof_prod_stopRest {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part g) σ₂.slots P) (ht : σ₂.pool.val t = some (c, p))
    (htok : σ₂.tok.val t = some Q) :
    ∃ r', Join p σ₂.rest r' ∧ BigJoin ((((σ₂.dropThr t).setRest r').dropTok t).part g)
      (((σ₂.dropThr t).setRest r').dropTok t).slots
      ((P.1, P.2.1, P.2.2.1, P.2.2.2.erase t) : Part 𝔸 W Fml) := by
  have hts : Slot.thr t ∈ σ₂.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨e, E, he, hje, -, hiE⟩ :=
    BigJoin.take2 (i := Slot.rest) (j := Slot.thr t) Cfg.rest_mem_slots hts (by simp) hP
  rw [Cfg.part_thr_of ht] at hje
  obtain ⟨u, hu, hpu⟩ := join_assoc hje (join_comm hiE)
  obtain ⟨x, hx, hxe⟩ := join_assoc' hpu (join_comm hu)
  refine ⟨x, hx, ?_⟩
  have hz₁ : BigJoin (((σ₂.dropThr t).setRest x).part g) ((σ₂.dropThr t).setRest x).slots P := by
    rw [Cfg.part_setRest, Cfg.slots_setRest, Cfg.part_dropThr, Cfg.slots_dropThr]
    exact BigJoin.del2 emp Cfg.rest_mem_slots (by simp) he hxe
  obtain ⟨r, hr', hjr⟩ := Cfg.bigJoin_dropTok t hz₁
  rw [Cfg.tokPart_of (σ := (σ₂.dropThr t).setRest x) htok] at hjr
  obtain rfl := join_runTok_eq hjr
  exact hr'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem Cfg.proof_prod_stop_out {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part g) σ₂.slots P) (ht : σ₂.pool.val t = some (c, p))
    (htok : σ₂.tok.val t = some Q) :
    ∃ E : Part 𝔸 W Fml, Join p E P ∧
      Join ((E.1, E.2.1, E.2.2.1, E.2.2.2.erase t) : Part 𝔸 W Fml) (runTok W t Q) E ∧
      BigJoin (((σ₂.dropThr t).dropTok t).part g) ((σ₂.dropThr t).dropTok t).slots
        ((E.1, E.2.1, E.2.2.1, E.2.2.2.erase t) : Part 𝔸 W Fml) := by
  have hts : Slot.thr t ∈ σ₂.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hP.take hts
  rw [Cfg.part_thr_of ht] at hpE
  have hz₁ : BigJoin ((σ₂.dropThr t).part g) (σ₂.dropThr t).slots E := by
    rw [Cfg.part_dropThr, Cfg.slots_dropThr]
    exact hE.congr fun k hk => (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _).symm
  obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok t hz₁
  rw [Cfg.tokPart_of (σ := σ₂.dropThr t) htok] at hjr
  obtain rfl := join_runTok_eq hjr
  exact ⟨E, hpE, join_comm hjr, hr⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_fits_stop_tgt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {gs g₁ gs'' z p : Part 𝔸 W Fml} {t : 𝔸}
    {Q : Fml} (hF : FitsAt sem σ gs z) (hth : σ.th.val t = some (Q, .running)) (hpQ : p ∈ sem Q)
    (h1 : Join g₁ (runTok W t Q) gs) (h2 : Join p gs'' g₁) :
    Fits sem (σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))) gs'' := by
  have hjs : Slot.ent t ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hth)
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env hF.prod
  obtain ⟨e, he, hje⟩ := hR.take (Finset.mem_erase.2 ⟨by simp, hjs⟩)
  rw [Cfg.part_ent_of hth] at hje
  obtain rfl : R = e := join_func hje (join_comm (join_emp e))
  obtain ⟨m, hm, hg₁m⟩ := join_assoc h1 hgR
  obtain ⟨n, hn, hgn⟩ := join_assoc (join_comm h2) hg₁m
  obtain ⟨pr, hpr, hprn⟩ := join_assoc' hn (join_comm hm)
  obtain ⟨w, hw, hwz⟩ := join_assoc' hgn hprn
  have hzt : z.2.2.2.val t = some ⟨Q⟩ := hF.agree.runs t Q hth
  obtain rfl := join_cancel hwz (join_runTok_erase hzt)
  refine ⟨_, ?_, hF.agree.thStop hth p, hF.good.thIns t _ fun p' h => ?_, hF.out⟩
  · rw [Cfg.part_thIns, Cfg.slots_thIns, Finset.insert_eq_of_mem hjs, Cfg.part_env σ gs gs'',
      Function.update_comm (by simp)]
    exact BigJoin.keep2 Cfg.env_mem_slots hjs (by simp) he hpr hw
  · cases h
    exact hpQ

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_fits_gone_tgt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {gs gs'' z : Part 𝔸 W Fml} {t : 𝔸}
    {Q : Fml} (hF : FitsAt sem σ gs z) (hth : σ.th.val t = none)
    (h1 : Join gs'' (runTok W t Q) gs) : Fits sem σ gs'' := by
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env hF.prod
  obtain ⟨m, hm, hg₁m⟩ := join_assoc h1 hgR
  obtain ⟨w, hw, hwz⟩ := join_assoc' hg₁m (join_comm hm)
  have hzt : z.2.2.2.val t = some ⟨Q⟩ :=
    run_mono ⟨R, join_comm hgR⟩ (runTok_sub ⟨gs'', h1⟩)
  obtain rfl := join_cancel hwz (join_runTok_erase hzt)
  refine ⟨_, ?_, hF.agree.runDel (fun Q' h => by rw [hth] at h; cases h), hF.good, hF.out⟩
  exact BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) hw

theorem Cfg.proof_fresh_of_supports {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) σ) {m : 𝔸} (hm : m ∉ D) :
    m ∉ σ.pool.dom ∧ m ∉ σ.out.dom ∧ m ∉ σ.tok.dom ∧ σ.lk.val m = none ∧
      σ.th.val m = none := by
  obtain ⟨hT, hp, ho, -, ht⟩ := Cfg.supports_iff.1 h
  obtain ⟨hl, hh⟩ := Tbl.supports_iff.1 hT
  exact ⟨fun e => hm (FMap.dom_subset_of_supports hp e), fun e => hm (FMap.dom_subset_of_supports ho e),
    fun e => hm (FMap.dom_subset_of_supports ht e),
    FMap.not_mem_dom_iff.1 fun e => hm (FMap.dom_subset_of_supports hl e),
    FMap.not_mem_dom_iff.1 fun e => hm (FMap.dom_subset_of_supports hh e)⟩

theorem CellFree.proof_join {n : 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c) (ha : CellFree n a)
    (hb : CellFree n b) : CellFree n c := by
  intro cc hc
  have hj := cells_at h n
  rw [hc] at hj
  cases hxa : a.2.2.1.val n with
  | none =>
    rw [hxa] at hj
    exact hb cc (OJoin.none_left_iff.1 hj).symm
  | some ca =>
    rw [hxa] at hj
    cases hxb : b.2.2.1.val n with
    | none =>
      rw [hxb] at hj
      have e : cc = ca := Option.some.inj (OJoin.none_right_iff.1 hj)
      subst e
      exact ha cc hxa
    | some cb =>
      rw [hxb] at hj
      obtain ⟨-, -, -, -, h5⟩ := LCell.cjoin_iff.1 (OJoin.some_iff.1 hj)
      rw [h5, ha ca hxa, hb cb hxb]
      rfl

theorem CellFree.proof_emp (n : 𝔸) : CellFree n (emp : Part 𝔸 W Fml) := by
  intro c hc
  rw [part_emp] at hc
  exact absurd hc (by simp)

theorem CellFree.proof_bigJoin {ι : Type*} [DecidableEq ι] {n : 𝔸} {f : ι → Part 𝔸 W Fml}
    {s : Finset ι} {w : Part 𝔸 W Fml} (h : BigJoin f s w) (hf : ∀ i ∈ s, CellFree n (f i)) :
    CellFree n w := by
  induction h with
  | empty => exact CellFree.proof_emp n
  | @insert i s r x hi _ hj ih =>
    exact CellFree.proof_join hj (hf i (Finset.mem_insert_self i s))
      (ih fun j hjs => hf j (Finset.mem_insert_of_mem hjs))

theorem CellFree.proof_of_sub_none {n : 𝔸} {y w : Part 𝔸 W Fml} (h : Sub y w)
    (hw : w.2.2.1.val n = none) : CellFree n y := by
  obtain ⟨r, hr⟩ := h
  intro c hc
  have hj := cells_at hr n
  rw [hc, hw] at hj
  cases hrn : r.2.2.1.val n with
  | none => rw [hrn] at hj; exact absurd hj (by simp [OJoin])
  | some _ => rw [hrn] at hj; exact hj.elim

theorem CellFree.proof_of_sub {n : 𝔸} {y w : Part 𝔸 W Fml} (h : Sub y w) (hw : CellFree n w) :
    CellFree n y := by
  obtain ⟨r, hr⟩ := h
  intro c hc
  cases hw' : w.2.2.1.val n with
  | none => exact CellFree.proof_of_sub_none ⟨r, hr⟩ hw' c hc
  | some cw =>
    have hj := cells_at hr n
    rw [hc, hw'] at hj
    exact held_false_of_ojoin (OJoin.comm hj) (hw cw hw')

theorem proof_sub_of_slot {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {w : Part 𝔸 W Fml} {i : ι} (h : BigJoin f s w) (hi : i ∈ s) : Sub (f i) w := by
  obtain ⟨r, -, hr⟩ := h.take hi
  exact Sub.of_join_left hr

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem Cfg.proof_bj_decomp {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g) σ.slots z) :
    ∃ R₁ t, BigJoin (σ.part emp) ((σ.slots.erase .env).erase .rest) R₁ ∧ Join σ.rest R₁ t ∧
      Join g t z := by
  obtain ⟨R, hR, hj⟩ := h.take Cfg.env_mem_slots
  obtain ⟨R₁, hR₁, hj₁⟩ := hR.take (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩)
  refine ⟨R₁, R, hR₁.congr fun i hi => ?_, hj₁, hj⟩
  have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  cases i <;> first | rfl | exact absurd rfl h1

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem Cfg.proof_bj_comp {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z R₁ t : Part 𝔸 W Fml}
    (h1 : BigJoin (σ.part emp) ((σ.slots.erase .env).erase .rest) R₁) (h2 : Join σ.rest R₁ t)
    (h3 : Join g t z) : BigJoin (σ.part g) σ.slots z := by
  refine BigJoin.of_take Cfg.env_mem_slots (BigJoin.of_take
    (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩) (h1.congr fun i hi => ?_) h2) h3
  have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  cases i <;> first | rfl | exact absurd rfl h1

end

theorem proof_phantom_congr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} {σ σ₁ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y Q}
    {ph : Part 𝔸 W Fml}
    (h : BigJoin (fun a => ((y.pool.th.val a).map fun e => e.2.part).getD emp)
      (y.pool.th.dom.filter fun a => a ∉ y.priv ∧ a ∉ σ.th.dom) ph)
    (hph : ∀ a ∈ y.pool.th.dom, a ∉ y.priv → (a ∈ σ₁.th.dom ↔ a ∈ σ.th.dom) ∨
      ((y.pool.th.val a).map fun e => e.2.part).getD emp = emp) :
    BigJoin (fun a => ((y.pool.th.val a).map fun e => e.2.part).getD emp)
      (y.pool.th.dom.filter fun a => a ∉ y.priv ∧ a ∉ σ₁.th.dom) ph := by
  refine SSA.V35c1ddb8.BigJoin.add_emp (s := (y.pool.th.dom.filter fun a => a ∉ y.priv ∧ a ∉ σ.th.dom) ∩
    (y.pool.th.dom.filter fun a => a ∉ y.priv ∧ a ∉ σ₁.th.dom)) Finset.inter_subset_right ?_
    (SSA.V35c1ddb8.BigJoin.drop_emp Finset.inter_subset_left ?_ h)
  · intro a ha hn
    simp only [Finset.mem_inter, Finset.mem_filter] at ha hn
    rcases hph a ha.1 ha.2.1 with h1 | h1
    · exact absurd ⟨⟨ha.1, ha.2.1, fun h2 => ha.2.2 (h1.2 h2)⟩, ha⟩ hn
    · exact h1
  · intro a ha hn
    simp only [Finset.mem_inter, Finset.mem_filter] at ha hn
    rcases hph a ha.1 ha.2.1 with h1 | h1
    · exact absurd ⟨ha, ⟨ha.1, ha.2.1, fun h2 => ha.2.2 (h1.1 h2)⟩⟩ hn
    · exact h1

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem proof_part_emp_of_stop {g₀ g₁' p M : Part 𝔸 W Fml} {P H : Finset 𝔸} {a : 𝔸} {Q Q' : Fml}
    (hX : Join g₁' (runTok W a Q) g₀) (haP : a ∉ P)
    (hA : Join (markHeld H (stripTok P g₁')) p M)
    (hB : Join M (runTok W a Q') (markHeld H (stripTok P g₀))) : p = emp := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := part_join_iff.1 hX
  obtain ⟨hA1, hA2, hA3, hA4⟩ := part_join_iff.1 hA
  obtain ⟨hB1, hB2, hB3, hB4⟩ := part_join_iff.1 hB
  have h1 : p.1 = emp := by
    have a1 : Join g₁'.1 emp g₀.1 := hX1
    have b1 : Join M.1 emp g₀.1 := hB1
    have c1 : Join g₁'.1 p.1 M.1 := hA1
    rw [← join_func b1 (join_emp _), join_func a1 (join_emp _)] at c1
    exact join_cancel (join_comm c1) (join_comm (join_emp _))
  have h2 : p.2.1 = emp := by
    have a2 : Join g₁'.2.1 emp g₀.2.1 := hX2
    have b2 : Join M.2.1 emp (g₀.2.1.without P) := hB2
    have c2 : Join (g₁'.2.1.without P) p.2.1 M.2.1 := hA2
    rw [← join_func b2 (join_emp _), join_func a2 (join_emp _)] at c2
    exact join_cancel (join_comm c2) (join_comm (join_emp _))
  have h3 : p.2.2.1 = emp := by
    have a3 : Join g₁'.2.2.1 emp g₀.2.2.1 := hX3
    have b3 : Join M.2.2.1 emp ((g₀.2.2.1.without P).mapOn H fun c => c.setHeld true) := hB3
    have c3 : Join ((g₁'.2.2.1.without P).mapOn H fun c => c.setHeld true) p.2.2.1 M.2.2.1 := hA3
    rw [← join_func b3 (join_emp _), join_func a3 (join_emp _)] at c3
    exact join_cancel (join_comm c3) (join_comm (join_emp _))
  have h4 : p.2.2.2 = emp := by
    have a4 : Join g₁'.2.2.2 (FMap.single a ⟨Q⟩) g₀.2.2.2 := hX4
    have b4 : Join M.2.2.2 (FMap.single a ⟨Q'⟩) (g₀.2.2.2.without P) := hB4
    have c4 : Join (g₁'.2.2.2.without P) p.2.2.2 M.2.2.2 := hA4
    have a4' := FMap.join_without a4 P
    have esg : (FMap.single a (⟨Q⟩ : Excl Fml)).without P = FMap.single a ⟨Q⟩ := by
      refine FMap.ext_val (funext fun b => ?_)
      show (if b ∈ P then none else (FMap.single a (⟨Q⟩ : Excl Fml)).val b) = _
      by_cases hb : b = a
      · subst hb
        rw [ite_eq_right haP]
      · rw [FMap.val_single_of_ne hb]
        split_ifs <;> rfl
    rw [esg] at a4'
    obtain ⟨bc, hbc1, hbc2⟩ := join_assoc c4 b4
    have hsq : bc = FMap.single a ⟨Q⟩ := join_cancel (join_comm hbc2) (join_comm a4')
    rw [hsq] at hbc1
    have hd := FMap.join_dom hbc1
    have hdis := FMap.join_excl_disjoint hbc1
    simp only [FMap.dom_single] at hd hdis
    refine FMap.eq_empty_of_dom ?_
    refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
    have hb' : b ∈ ({a} : Finset 𝔸) := by rw [hd]; exact Finset.mem_union_left _ hb
    exact Finset.disjoint_left.1 hdis hb hb'
  obtain ⟨p1, p2, p3, p4⟩ := p
  simp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

end

theorem proof_bdPerm_seen {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} {D : Finset 𝔸}
    (hP : Proph pre x) (hwD : x.wait ⊆ D) {n : 𝔸} (hn : n ∈ D) :
    bdPerm pre n ∈ D ∪ (pre.map Prod.snd).toFinset := by
  rcases bdPerm_mem pre n with h | h | h
  · rw [h]
    exact Finset.mem_union_left _ hn
  · refine Finset.mem_union_left _ (hwD ?_)
    simp only [List.mem_toFinset, List.mem_map] at h
    obtain ⟨c, hc, hc'⟩ := h
    rw [← hc']
    exact hP.wait c hc
  · exact Finset.mem_union_right _ h

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem proof_target_supports (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hP : Proph pre y)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y) :
    Supports (↑(D ∪ (pre.map Prod.snd).toFinset) : Set 𝔸) σ' ∧
      Supports (↑D : Set 𝔸) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') := by
  set U := (pre.map Prod.snd).toFinset with hU
  set ρ := bdPerm pre with hρ
  set X := D ∪ U with hX
  obtain ⟨-, -, hDenv, hDwait, -, -, -, -⟩ := LzSt.supports_iff.1 hyD
  obtain ⟨hDopool, -, hDoenv, -, hDopriv⟩ := LibSt.supports_iff.1 hDenv
  have hDX : (↑D : Set 𝔸) ⊆ ↑X := Finset.coe_subset.2 Finset.subset_union_left
  have hρseen : ∀ n ∈ y.seen, ρ n ∈ X := fun n hn => proof_bdPerm_seen hP hDwait (hInv.seenD hyD hn)
  -- the rest of the source, renamed
  have hρy : Supports (↑X : Set 𝔸) (ρ • y.pool) := by
    refine (hInv.seenPool.smul ρ).mono ?_
    rintro _ ⟨n, hn, rfl⟩
    exact hρseen n hn
  obtain ⟨hρT, hρp, hρo, -, hρt⟩ := Cfg.supports_iff.1 hρy
  obtain ⟨hρl, hρh⟩ := Tbl.supports_iff.1 hρT
  obtain ⟨hσT, -, -, -, -⟩ := Cfg.supports_iff.1 hσD
  obtain ⟨hσl, hσh⟩ := Tbl.supports_iff.1 hσT
  have hval : ∀ {β : Type u} [MulAction (FinPerm 𝔸) β] {m₁ : FMap 𝔸 β} {m₂ : FMap 𝔸 β} {a : 𝔸}
      {b : β}, Supports (↑X : Set 𝔸) m₁ → Supports (↑D : Set 𝔸) m₂ →
      (m₁.val a = some b ∨ m₂.val a = some b) →
      a ∈ (↑X : Set 𝔸) ∧ Supports (↑X : Set 𝔸) b := by
    intro β _ m₁ m₂ a b h₁ h₂ h
    rcases h with h | h
    · exact ⟨FMap.dom_subset_of_supports h₁ (FMap.mem_dom_of_eq_some h), FMap.supports_val h₁ h⟩
    · have h₂' : Supports (↑X : Set 𝔸) m₂ := h₂.mono hDX
      exact ⟨FMap.dom_subset_of_supports h₂' (FMap.mem_dom_of_eq_some h), FMap.supports_val h₂' h⟩
  have hlk : Supports (↑X : Set 𝔸) σ'.lk := FMap.proof_supports_of_vals fun ℓ e he => by
    refine hval hρl hσl ?_
    rw [hTbl.lk ℓ] at he
    revert he
    cases (ρ • y.pool).lk.val ℓ with
    | some e' => dsimp only; split_ifs <;> intro he <;> simp_all
    | none => dsimp only; split_ifs <;> intro he <;> simp_all
  have hth : Supports (↑X : Set 𝔸) σ'.th := FMap.proof_supports_of_vals fun a e he => by
    refine hval hρh hσh ?_
    rw [hTbl.th a] at he
    revert he
    split_ifs <;> intro he <;> simp_all
  -- the rest slot
  have hW := part_W1 (Fml := Fml) H.w1
  obtain ⟨r₀, ph, hr₀, hph, hrest⟩ := hPool.rest
  have hrs : supp y.pool.rest ⊆ y.seen :=
    supports_iff_supp.1 (Cfg.supports_iff.1 hInv.seenPool).2.2.2.1
  have hr₀s : supp r₀ ⊆ y.seen := by
    rw [hW _ _ _ hr₀] at hrs; exact Finset.union_subset_left hrs
  have hTs := Cfg.supports_tbl hInv.seenPool
  have hphs : supp ph ⊆ y.seen := BigJoin.supp_subset hW hph fun a _ => by
    cases hv : y.pool.th.val a with
    | none => simp only [Option.map_none, Option.getD_none, supp_emp]; exact Finset.empty_subset _
    | some e =>
      obtain ⟨Q, e⟩ := e
      have he := (Tbl.supports_th hTs hv).2.2
      cases e with
      | running => simp only [Option.map_some, Option.getD_some, ThrE.part, supp_emp]
                   exact Finset.empty_subset _
      | stopped q => simpa [ThrE.part] using ThrE.supp_of_stopped he
  have hsm : ∀ q : Part 𝔸 W Fml, supp q ⊆ y.seen → supp (ρ • q) ⊆ X := fun q hq n hn => by
    have h := hq (mem_supp_smul.1 hn)
    have e1 : n = ρ (ρ⁻¹ n) := by simp
    rw [e1]; exact hρseen _ h
  have hrest' : Supports (↑X : Set 𝔸) σ'.rest := by
    refine supports_iff_supp.2 ?_
    rw [hW _ _ _ hrest]
    exact Finset.union_subset (hsm _ hr₀s) (hsm _ hphs)
  refine ⟨Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨hlk, hth⟩, ?_, ?_, hrest', ?_⟩, ?_⟩
  · rw [hPool.pool]; exact hρp
  · rw [hPool.out]; exact hρo
  · rw [hPool.tok]; exact hρt
  · -- the part of the liberal environment
    have hsX : Supports (↑D : Set 𝔸) x'.pool := BackLib.supports_pool H.fzEq hLib hDopool hσD hInv.pcD
    have hgE : E.part x'.env = E.part y.env.env := congrArg E.part hLib.env
    have hsgE : Supports (↑D : Set 𝔸) (E.part x'.env) := by
      rw [hgE]
      exact supports_iff_supp.2 (H.named.supp_part (hInv.seenG.trans (hInv.seenD hyD)) hDoenv)
    have hprod : BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod := by
      rw [hgE]; exact hLib.prod
    have hpr := Cfg.supports_prod hsX hsgE hprod
    have hpv : x'.priv ⊆ D := by
      rw [hLib.priv]; exact Finset.union_subset hDopriv hInv.pcD
    intro π hπ
    show π • stripTok x'.priv x'.prod = stripTok x'.priv x'.prod
    rw [stripTok_smul, FinPerm.map_eq_of_fixes fun a ha => hπ a (Finset.mem_coe.2 (hpv ha)), hpr π hπ]

theorem TAct.proof_val_ne {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {m : 𝔸} (hm : m ≠ (Lbl.ent l)) :
    T'.lk.val m = T.lk.val m ∧ T'.th.val m = T.th.val m := by
  cases h with
  | fork => exact ⟨rfl, FMap.val_insert_of_ne _ hm _⟩
  | stop => exact ⟨rfl, FMap.val_insert_of_ne _ hm _⟩
  | join => exact ⟨rfl, FMap.val_erase_of_ne _ hm⟩
  | detach => exact ⟨rfl, FMap.val_erase_of_ne _ hm⟩
  | newlock => exact ⟨FMap.val_insert_of_ne _ hm _, rfl⟩
  | acquire => exact ⟨FMap.val_insert_of_ne _ hm _, rfl⟩
  | release => exact ⟨FMap.val_insert_of_ne _ hm _, rfl⟩
  | destroy => exact ⟨FMap.val_erase_of_ne _ hm, rfl⟩

theorem TAct.proof_lift {T T₂ T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hlk : T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l)) :
    ∃ T₂', TAct sem T₂ p l T₂' p' ∧
      (∀ m, T₂'.lk.val m = if m = (Lbl.ent l) then T'.lk.val m else T₂.lk.val m) ∧
      (∀ m, T₂'.th.val m = if m = (Lbl.ent l) then T'.th.val m else T₂.th.val m) := by
  cases h with
  | fork a Q ha hj =>
    refine ⟨T₂.thIns a (Q, .running), .fork a Q (hth.trans ha) hj, fun m => ?_, fun m => ?_⟩
    · by_cases hm : m = a
      · subst hm; simpa [Tbl.thIns, Lbl.ent] using hlk
      · simp [Tbl.thIns, hm, Lbl.ent]
    · by_cases hm : m = a
      · subst hm; simp [Tbl.thIns, Lbl.ent]
      · simp [Tbl.thIns, hm, Lbl.ent]
  | stop a Q pq ha hpq hj =>
    refine ⟨T₂.thIns a (Q, .stopped pq), .stop a Q pq (hth.trans ha) hpq hj, fun m => ?_,
      fun m => ?_⟩
    · by_cases hm : m = a
      · subst hm; simpa [Tbl.thIns, Lbl.ent] using hlk
      · simp [Tbl.thIns, hm, Lbl.ent]
    · by_cases hm : m = a
      · subst hm; simp [Tbl.thIns, Lbl.ent]
      · simp [Tbl.thIns, hm, Lbl.ent]
  | join a Q pq hj ha hj' =>
    refine ⟨T₂.thDel a, .join a Q pq hj (hth.trans ha) hj', fun m => ?_, fun m => ?_⟩
    · by_cases hm : m = a
      · subst hm; simpa [Tbl.thDel, Lbl.ent] using hlk
      · simp [Tbl.thDel, hm, Lbl.ent]
    · by_cases hm : m = a
      · subst hm; simp [Tbl.thDel, Lbl.ent]
      · simp [Tbl.thDel, hm, Lbl.ent]
  | detach a Q e hj hQ ha he =>
    refine ⟨T₂.thDel a, .detach a Q e hj hQ (hth.trans ha) he, fun m => ?_, fun m => ?_⟩
    · by_cases hm : m = a
      · subst hm; simpa [Tbl.thDel, Lbl.ent] using hlk
      · simp [Tbl.thDel, hm, Lbl.ent]
    · by_cases hm : m = a
      · subst hm; simp [Tbl.thDel, Lbl.ent]
      · simp [Tbl.thDel, hm, Lbl.ent]
  | newlock ℓ R pR hP hl hpR hj hj' =>
    refine ⟨T₂.lkIns ℓ (R, .free pR), .newlock ℓ R pR hP (hlk.trans hl) hpR hj hj', fun m => ?_,
      fun m => ?_⟩
    · by_cases hm : m = ℓ
      · subst hm; simp [Tbl.lkIns, Lbl.ent]
      · simp [Tbl.lkIns, hm, Lbl.ent]
    · by_cases hm : m = ℓ
      · subst hm; simpa [Tbl.lkIns, Lbl.ent] using hth
      · simp [Tbl.lkIns, hm, Lbl.ent]
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    refine ⟨T₂.lkIns ℓ (cl.fml, .held), .acquire ℓ cl r hh hj (hlk.trans hl) hj₁ hj', fun m => ?_,
      fun m => ?_⟩
    · by_cases hm : m = ℓ
      · subst hm; simp [Tbl.lkIns, Lbl.ent]
      · simp [Tbl.lkIns, hm, Lbl.ent]
    · by_cases hm : m = ℓ
      · subst hm; simpa [Tbl.lkIns, Lbl.ent] using hth
      · simp [Tbl.lkIns, hm, Lbl.ent]
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    refine ⟨T₂.lkIns ℓ (cl.fml, .free pR), .release ℓ cl pR hh hj (hlk.trans hl) hpR hj₀ hj',
      fun m => ?_, fun m => ?_⟩
    · by_cases hm : m = ℓ
      · subst hm; simp [Tbl.lkIns, Lbl.ent]
      · simp [Tbl.lkIns, hm, Lbl.ent]
    · by_cases hm : m = ℓ
      · subst hm; simpa [Tbl.lkIns, Lbl.ent] using hth
      · simp [Tbl.lkIns, hm, Lbl.ent]
  | destroy ℓ R r hj hl hj' =>
    refine ⟨T₂.lkDel ℓ, .destroy ℓ R r hj (hlk.trans hl) hj', fun m => ?_, fun m => ?_⟩
    · by_cases hm : m = ℓ
      · subst hm; simp [Tbl.lkDel, Lbl.ent]
      · simp [Tbl.lkDel, hm, Lbl.ent]
    · by_cases hm : m = ℓ
      · subst hm; simpa [Tbl.lkDel, Lbl.ent] using hth
      · simp [Tbl.lkDel, hm, Lbl.ent]

end

theorem TAct.proof_prodAt {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} {i : Slot 𝔸} (h : TAct sem σ.toTbl p l T' p')
    (hz : BigJoin (σ.part g) σ.slots z) (hi : i ∈ σ.slots) (hie : ∀ a, i ≠ .ent a)
    (hil : ∀ ℓ, i ≠ .lock ℓ) (hp : σ.part g i = p)
    (hnew : ∀ a ∈ l.made, a ∉ z.2.1.dom ∧ a ∉ z.2.2.1.dom)
    (hacq : ∀ ℓ r, l = .acquire ℓ r → ∀ cz, z.2.2.1.val ℓ = some cz → cz.held = false) :
    ∃ z', BigJoin (Function.update ((σ.withTbl T').part g) i p') (σ.withTbl T').slots z' ∧
      stripTok {(Lbl.ent l)} z' = stripTok {(Lbl.ent l)} z ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨E, hE, hpE⟩ := hz.take hi
  rw [hp] at hpE
  have hpz : Sub p z := Sub.of_join_left hpE
  cases h with
  | fork a Q ha hj =>
    have hz' : a ∉ z.2.1.dom := (hnew a (by simp [Lbl.made])).1
    obtain ⟨x, hx, hxE⟩ := join_xchg hpE (join_hdl_of_not_mem Q hz')
    obtain rfl := join_func hj hx
    have hjs : Slot.ent a ∉ σ.slots := by
      rw [Cfg.ent_mem_slots]
      exact FMap.not_mem_dom_iff.2 ha
    refine ⟨((z.1, z.2.1.insert a ⟨Q⟩, z.2.2) : Part 𝔸 W Fml), ?_, ?_, rfl⟩
    · rw [Cfg.part_thIns, Cfg.slots_thIns]
      exact BigJoin.add2 hi hjs hE (join_comm (join_emp E)) hxE
    · exact (proof_stripTok_eq_of_join (join_hdl_of_not_mem Q hz') rfl (proof_tkn_hdl a Q).subset).symm
  | stop a Q pq ha hpq hj =>
    have hjs : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hie a).symm, hjs⟩)
    rw [Cfg.part_ent_of ha] at hje
    obtain rfl : E = e := join_func hje (join_comm (join_emp e))
    obtain ⟨E', hE', hp'⟩ := join_assoc (join_comm hj) hpE
    refine ⟨z, ?_, rfl, rfl⟩
    rw [Cfg.part_thIns, Cfg.slots_thIns, Finset.insert_eq_of_mem hjs]
    exact BigJoin.keep2 hi hjs (hie a) he hE' hp'
  | join a Q pq hj ha hj' =>
    have hjs : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hie a).symm, hjs⟩)
    rw [Cfg.part_ent_of ha] at hje
    have hz' : z.2.1.val a = some ⟨Q⟩ := hdl_sub (Sub.trans (Sub.of_join_right hj) hpz)
    obtain ⟨y, hy, hyh⟩ := join_xchg hj hpE
    obtain rfl : y = _ := join_cancel hyh (join_hdl_erase hz')
    obtain ⟨x, hx, hxe⟩ := join_assoc' hy hje
    obtain rfl := join_func hj' hx
    refine ⟨_, ?_, proof_stripTok_eq_of_join (join_hdl_erase hz') rfl (proof_tkn_hdl a Q).subset, rfl⟩
    rw [Cfg.part_thDel, Cfg.slots_thDel]
    exact BigJoin.del2 emp hi (hie a) he hxe
  | detach a Q e₀ hj hQ ha he₀ =>
    have hjs : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hie a).symm, hjs⟩)
    rw [Cfg.part_ent_of ha, show ((Q, e₀) : Fml × ThrE (Part 𝔸 W Fml)).2.part = emp from he₀]
      at hje
    obtain rfl : E = e := join_func hje (join_comm (join_emp e))
    have hz' : z.2.1.val a = some ⟨Q⟩ := hdl_sub (Sub.trans (Sub.of_join_right hj) hpz)
    obtain ⟨y, hy, hyh⟩ := join_xchg hj hpE
    obtain rfl : y = _ := join_cancel hyh (join_hdl_erase hz')
    refine ⟨_, ?_, proof_stripTok_eq_of_join (join_hdl_erase hz') rfl (proof_tkn_hdl a Q).subset, rfl⟩
    rw [Cfg.part_thDel, Cfg.slots_thDel]
    exact BigJoin.del2 emp hi (hie a) he hy
  | newlock ℓ R pR hP hl hpR hj hj' =>
    have hz' : ℓ ∉ z.2.2.1.dom := (hnew ℓ (by simp [Lbl.made])).2
    have hjs : Slot.lock ℓ ∉ σ.slots := by
      rw [Cfg.lock_mem_slots]
      exact FMap.not_mem_dom_iff.2 hl
    obtain ⟨E', hE', hp₀⟩ := join_assoc (join_comm hj) hpE
    obtain ⟨x, hx, hxE⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz')
    obtain rfl := join_func hj' hx
    refine ⟨_, ?_, (proof_stripTok_eq_of_join (join_cell_of_not_mem (LCell.full false R) hz') rfl
      (proof_tkn_cell ℓ _).subset).symm, rfl⟩
    rw [Cfg.part_lkIns, Cfg.slots_lkIns]
    exact BigJoin.add2 hi hjs hE hE' hxE
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.trans (Sub.of_join_right hj) hpz)
    have hs : cl.held = cz.held := by rw [hh, hacq ℓ r rfl cz hcz]
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
    obtain ⟨y, hy, hyE⟩ := join_xchg hx (cell_flip_part hxc hcz hs true)
    obtain rfl := join_func hj₁ hy
    obtain ⟨u, hu, hue⟩ := join_assoc' hyE hje
    obtain rfl := join_func hj' hu
    refine ⟨((z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld true), z.2.2.2) : Part 𝔸 W Fml), ?_, ?_, rfl⟩
    · rw [Cfg.part_lkIns, Cfg.slots_lkIns, Finset.insert_eq_of_mem hjs]
      exact BigJoin.keep2 hi hjs (hil ℓ) he (join_comm (join_emp e)) hue
    · simp only [stripTok, Lbl.ent]
      rw [FMap.proof_without_insert _ (Finset.mem_singleton_self ℓ)]
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    obtain rfl : E = e := join_func hje (join_comm (join_emp e))
    obtain ⟨cz, hcz, hc⟩ := cell_sub (Sub.trans (Sub.of_join_right hj) hpz)
    have hs : cl.held = cz.held := by
      rcases hc with rfl | ⟨c₀, -, -, -, -, h5⟩
      · rfl
      · rw [h5, hh, Bool.or_true]
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
    obtain ⟨E', hE', hp₁⟩ := join_assoc (join_comm hj₀) hx
    obtain ⟨y, hy, hyE⟩ := join_xchg hp₁ (cell_flip_part hxc hcz hs false)
    obtain rfl := join_func hj' hy
    refine ⟨((z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld false), z.2.2.2) : Part 𝔸 W Fml), ?_, ?_, rfl⟩
    · rw [Cfg.part_lkIns, Cfg.slots_lkIns, Finset.insert_eq_of_mem hjs]
      exact BigJoin.keep2 hi hjs (hil ℓ) he hE' hyE
    · simp only [stripTok, Lbl.ent]
      rw [FMap.proof_without_insert _ (Finset.mem_singleton_self ℓ)]
  | destroy ℓ R r hj hl hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    have hz' : z.2.2.1.val ℓ = some (LCell.full false R) :=
      cell_full_sub (Sub.trans (Sub.of_join_right hj) hpz)
    obtain ⟨y, hy, hyc⟩ := join_xchg hj hpE
    obtain rfl : y = _ := join_cancel hyc (join_cell_erase hz')
    obtain ⟨x, hx, hxe⟩ := join_assoc' hy hje
    obtain rfl := join_func hj' hx
    refine ⟨_, ?_, proof_stripTok_eq_of_join (join_cell_erase hz') rfl (proof_tkn_cell ℓ _).subset, rfl⟩
    rw [Cfg.part_lkDel, Cfg.slots_lkDel]
    exact BigJoin.del2 emp hi (hil ℓ) he hxe

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem TAct.proof_tokEq {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {m : 𝔸}
    (h : TAct sem T p l T' p') (hn : m ≠ (Lbl.ent l)) (hg : m ∉ tkn (Lbl.gv l)) : TokEq m p' p := by
  have hc : ∀ c : LCell Fml, m ∉ tkn (cell W (Lbl.ent l) c) := fun c => by
    exact fun h => hn (Finset.mem_singleton.1 ((proof_tkn_cell _ _).subset h))
  have hh : ∀ Q : Fml, m ∉ tkn (hdl W (Lbl.ent l) Q) := fun Q => by
    exact fun h => hn (Finset.mem_singleton.1 ((proof_tkn_hdl _ _).subset h))
  cases h with
  | fork a Q ha hj =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (proof_join_tokEq hj (hh Q)).proof_symm
  | stop a Q pq ha hpq hj =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact proof_join_tokEq (join_comm hj) hg
  | join a Q pq hj ha hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (proof_join_tokEq hj' hg).proof_symm.proof_trans (proof_join_tokEq hj (hh Q))
  | detach a Q e hj hQ ha he =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact proof_join_tokEq hj (hh Q)
  | newlock ℓ R pR hP hl hpR hj hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (proof_join_tokEq hj' (hc _)).proof_symm.proof_trans (proof_join_tokEq (join_comm hj) hg)
  | acquire ℓ cl r hh' hj hl hj₁ hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (proof_join_tokEq hj' hg).proof_symm.proof_trans ((proof_join_tokEq hj₁ (hc _)).proof_symm.proof_trans (proof_join_tokEq hj (hc _)))
  | release ℓ cl pR hh' hj hl hpR hj₀ hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (proof_join_tokEq hj' (hc _)).proof_symm.proof_trans
      ((proof_join_tokEq (join_comm hj₀) hg).proof_trans (proof_join_tokEq hj (hc _)))
  | destroy ℓ R r hj hl hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (proof_join_tokEq hj' hg).proof_symm.proof_trans (proof_join_tokEq hj (hc _))

theorem TAct.proof_tbl_eq {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') :
    (∀ m, ¬ (m = (Lbl.ent l) ∧ (Lbl.isLk l) = true) → T'.lk.val m = T.lk.val m) ∧
      (∀ m, ¬ (m = (Lbl.ent l) ∧ (Lbl.isLk l) = false) → T'.th.val m = T.th.val m) := by
  cases h <;>
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩ <;>
    simp_all [Lbl.ent, Lbl.isLk, Tbl.thIns, Tbl.thDel, Tbl.lkIns, Tbl.lkDel]

theorem TAct.proof_ent_mem {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hm : l.made = ∅) :
    (Lbl.ent l) ∈ T.lk.dom ∪ T.th.dom := by
  cases h with
  | fork a Q ha hj => simp [Lbl.made] at hm
  | newlock ℓ R pR hP hl hpR hj hj' => simp [Lbl.made] at hm
  | stop a Q pq ha => exact Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha)
  | join a Q pq hj ha => exact Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha)
  | detach a Q e hj hQ ha => exact Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha)
  | acquire ℓ cl r hh hj hl => exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl)
  | release ℓ cl pR hh hj hl => exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl)
  | destroy ℓ R r hj hl => exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl)

theorem TAct.proof_retable {T T' T₂ : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p')
    (hlk : (Lbl.isLk l) = true → T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : (Lbl.isLk l) = false → T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l) ∨
      ((∃ a, l = .detach a) ∧ ∃ Q e e₂, T.th.val (Lbl.ent l) = some (Q, e) ∧
        T₂.th.val (Lbl.ent l) = some (Q, e₂) ∧ e₂.part = emp)) :
    ∃ T₂', TAct sem T₂ p l T₂' p' ∧
      (∀ m, T₂'.lk.val m = if m = (Lbl.ent l) ∧ (Lbl.isLk l) = true then T'.lk.val m else T₂.lk.val m) ∧
      (∀ m, T₂'.th.val m = if m = (Lbl.ent l) ∧ (Lbl.isLk l) = false then T'.th.val m else T₂.th.val m) := by
  cases h with
  | fork a Q ha hj =>
    have e : T₂.th.val a = T.th.val a := by
      rcases hth rfl with e | ⟨⟨b, hb⟩, -⟩
      · exact e
      · cases hb
    refine ⟨T₂.thIns a (Q, .running), .fork a Q (e.trans ha) hj, fun m => ?_, fun m => ?_⟩ <;>
      by_cases hm : m = a <;> simp [hm, Lbl.ent, Lbl.isLk, Tbl.thIns]
  | stop a Q pq ha hpq hj =>
    have e : T₂.th.val a = T.th.val a := by
      rcases hth rfl with e | ⟨⟨b, hb⟩, -⟩
      · exact e
      · cases hb
    refine ⟨T₂.thIns a (Q, .stopped pq), .stop a Q pq (e.trans ha) hpq hj, fun m => ?_,
      fun m => ?_⟩ <;> by_cases hm : m = a <;> simp [hm, Lbl.ent, Lbl.isLk, Tbl.thIns]
  | join a Q pq hj ha hj' =>
    have e : T₂.th.val a = T.th.val a := by
      rcases hth rfl with e | ⟨⟨b, hb⟩, -⟩
      · exact e
      · cases hb
    refine ⟨T₂.thDel a, .join a Q pq hj (e.trans ha) hj', fun m => ?_, fun m => ?_⟩ <;>
      by_cases hm : m = a <;> simp [hm, Lbl.ent, Lbl.isLk, Tbl.thDel]
  | detach a Q e₀ hj hQ ha he =>
    have key : ∃ e₂ : ThrE (Part 𝔸 W Fml), T₂.th.val a = some (Q, e₂) ∧ e₂.part = emp := by
      rcases hth rfl with e | ⟨-, Q', e, e₂, h1, h2, h3⟩
      · exact ⟨e₀, e.trans ha, he⟩
      · simp only [Lbl.ent] at h1 h2
        rw [ha] at h1
        obtain rfl : Q = Q' := (Prod.mk.inj (Option.some.inj h1)).1
        exact ⟨e₂, h2, h3⟩
    obtain ⟨e₂, h2, h3⟩ := key
    refine ⟨T₂.thDel a, .detach a Q e₂ hj hQ h2 h3, fun m => ?_, fun m => ?_⟩ <;>
      by_cases hm : m = a <;> simp [hm, Lbl.ent, Lbl.isLk, Tbl.thDel]
  | newlock ℓ R pR hP hl hpR hj hj' =>
    have e := hlk rfl
    refine ⟨T₂.lkIns ℓ (R, .free pR), .newlock ℓ R pR hP (e.trans hl) hpR hj hj', fun m => ?_,
      fun m => ?_⟩ <;> by_cases hm : m = ℓ <;> simp [hm, Lbl.ent, Lbl.isLk, Tbl.lkIns]
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    have e := hlk rfl
    refine ⟨T₂.lkIns ℓ (cl.fml, .held), .acquire ℓ cl r hh hj (e.trans hl) hj₁ hj', fun m => ?_,
      fun m => ?_⟩ <;> by_cases hm : m = ℓ <;> simp [hm, Lbl.ent, Lbl.isLk, Tbl.lkIns]
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    have e := hlk rfl
    refine ⟨T₂.lkIns ℓ (cl.fml, .free pR), .release ℓ cl pR hh hj (e.trans hl) hpR hj₀ hj',
      fun m => ?_, fun m => ?_⟩ <;> by_cases hm : m = ℓ <;> simp [hm, Lbl.ent, Lbl.isLk, Tbl.lkIns]
  | destroy ℓ R r hj hl hj' =>
    have e := hlk rfl
    refine ⟨T₂.lkDel ℓ, .destroy ℓ R r hj (e.trans hl) hj', fun m => ?_, fun m => ?_⟩ <;>
      by_cases hm : m = ℓ <;> simp [hm, Lbl.ent, Lbl.isLk, Tbl.lkDel]

end

theorem TAct.proof_fit_frame {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z a b a' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} (c₀ : Tree (thrSigF 𝔸 Fml S).R X)
    (hF : FitsAt sem σ g z) (hg : Join a b g) (h : TAct sem σ.toTbl a l T' a') (hl : l.plain) :
    ∃ g' z', Join a' b g' ∧ FitsAt sem (σ.withTbl T') g' z' := by
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (σ.pool.dom ∪ σ.out.dom)
  have ht₀p : t₀ ∉ σ.pool.dom := fun h' => ht₀ (Finset.mem_union_left _ h')
  have ht₀o : t₀ ∉ σ.out.dom := fun h' => ht₀ (Finset.mem_union_right _ h')
  obtain ⟨R₀, hR₀, hgR₀⟩ := Cfg.take_env hF.prod
  obtain ⟨bR, hbR, haz⟩ := join_assoc hg hgR₀
  have hbig : BigJoin (σ.part b) σ.slots bR :=
    BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR₀) hbR
  have hns : Slot.thr t₀ ∉ σ.slots := fun h' => ht₀p (Cfg.thr_mem_slots.1 h')
  have hF₀ : FitsAt sem (σ.setThr t₀ c₀ a) b z := by
    refine ⟨?_, hF.agree, hF.good, ?_⟩
    · rw [Cfg.part_setThr, Cfg.slots_setThr]
      exact BigJoin.put hns hbig haz
    · show Disjoint (σ.pool.insert t₀ (c₀, a)).dom σ.out.dom
      rw [FMap.dom_insert, Finset.disjoint_insert_left]
      exact ⟨ht₀o, hF.out⟩
  have hi : Slot.thr t₀ ∈ (σ.setThr t₀ c₀ a).slots := by
    rw [Cfg.slots_setThr]; exact Finset.mem_insert_self _ _
  obtain ⟨z', hz', hA, -, -⟩ := TAct.fitsAt (σ := σ.setThr t₀ c₀ a) h hF₀ hi
    (fun _ => by simp) (fun _ => by simp)
    (Cfg.part_thr_of (e := (c₀, a)) (FMap.val_insert_self _ _ _))
  have e1 : (σ.setThr t₀ c₀ a).withTbl T' = (σ.withTbl T').setThr t₀ c₀ a := rfl
  rw [e1, Cfg.slots_setThr, Cfg.part_setThr, Function.update_idem] at hz'
  obtain ⟨R₁, hR₁, haR₁⟩ := hz'.take (Finset.mem_insert_self _ _)
  rw [Function.update_self] at haR₁
  have hns' : Slot.thr t₀ ∉ (σ.withTbl T').slots := by
    rw [Cfg.thr_mem_slots]; exact ht₀p
  rw [Finset.erase_insert hns'] at hR₁
  have hR₁' : BigJoin ((σ.withTbl T').part b) (σ.withTbl T').slots R₁ :=
    hR₁.congr fun i hi' => Function.update_of_ne (fun e : i = Slot.thr t₀ => hns' (e ▸ hi')) _ _
  obtain ⟨R₂, hR₂, hbR₂⟩ := Cfg.take_env hR₁'
  obtain ⟨g', hg', hg'z⟩ := join_assoc' haR₁ hbR₂
  refine ⟨g', z', hg', ⟨BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR₂) hg'z, ?_,
    h.good hF.good, hF.out⟩⟩
  rw [Lbl.adj_plain hl] at hA
  exact hA

theorem NodeOf.proof_bind {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X X' : Type u} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') (f : X → Tree (thrSigF 𝔸 Fml S).R X') :
    NodeOf (Tree.bind c f) l B N (Tree.bind c' f) := by
  cases h <;> rw [Tree.bind_node] <;> constructor

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem TAct.proof_th_ent_none {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hlk : (Lbl.isLk l) = false) (hmade : l.made = ∅) (hpl : l.plain) :
    T'.th.val (Lbl.ent l) = none := by
  cases h with
  | fork => simp [Lbl.made] at hmade
  | stop => exact hpl.elim
  | join => simp [Lbl.ent, Tbl.thDel]
  | detach => simp [Lbl.ent, Tbl.thDel]
  | newlock => simp [Lbl.isLk] at hlk
  | acquire => simp [Lbl.isLk] at hlk
  | release => simp [Lbl.isLk] at hlk
  | destroy => simp [Lbl.isLk] at hlk

theorem TAct.proof_th_ent_mem {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hlk : (Lbl.isLk l) = false) (hmade : l.made = ∅) (hpl : l.plain) :
    (Lbl.ent l) ∈ T.th.dom := by
  cases h with
  | fork => simp [Lbl.made] at hmade
  | stop => exact hpl.elim
  | join a R pq hj ha => exact FMap.mem_dom_of_eq_some ha
  | detach a R e hj hQ ha => exact FMap.mem_dom_of_eq_some ha
  | newlock => simp [Lbl.isLk] at hlk
  | acquire => simp [Lbl.isLk] at hlk
  | release => simp [Lbl.isLk] at hlk
  | destroy => simp [Lbl.isLk] at hlk

end

theorem proof_rhs_lk_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} {ρ : FinPerm 𝔸} {Pc : Finset 𝔸} {y : LzSt 𝔸 S W Fml Y Q} {n : 𝔸}
    (X : Option (Fml × LockE (Part 𝔸 W Fml)))
    (hs : ∀ e, (ρ • y.pool).lk.val n = some e → n ∉ y.priv ∧ e.2.isHeld = true)
    (hn : (ρ • y.pool).lk.val n = none → n ∉ Pc ∧ n ∉ y.park.2.2.1.dom) :
    (match (ρ • y.pool).lk.val n with
      | some e => if n ∈ y.priv ∨ e.2.isHeld = false then some e else X
      | none => if n ∈ Pc ∨ n ∈ y.park.2.2.1.dom then none else X) = X := by
  cases h : (ρ • y.pool).lk.val n with
  | some e =>
    obtain ⟨h1, h2⟩ := hs e h
    simp [h1, h2]
  | none =>
    obtain ⟨h1, h2⟩ := hn h
    simp [h1, h2]

theorem proof_rhs_th_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} {ρ : FinPerm 𝔸} {Pc : Finset 𝔸} {y : LzSt 𝔸 S W Fml Y Q} {n : 𝔸}
    (X Xo : Option (Fml × ThrE (Part 𝔸 W Fml))) (P : Prop) [Decidable P]
    (h1 : n ∉ (ρ • y.pool).th.dom) (h2 : n ∉ Pc) (h3 : n ∉ y.park.2.1.dom) :
    (if n ∈ (ρ • y.pool).th.dom then (if P then Xo else none)
      else if n ∈ Pc ∨ n ∈ y.park.2.1.dom then none else X) = X := by
  rw [ite_eq_right h1, ite_eq_right (by tauto)]

theorem BackLib.proof_split {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} {fz : Z → Y} {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {o : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml} {x' : LibSt 𝔸 S W Fml Y Q}
    (hL : BackLib fz U Pc D σ o gE x') (hPc : Disjoint Pc (o.pool.lk.dom ∪ o.pool.th.dom))
    (ho : BigJoin (o.pool.part gE) o.pool.slots o.prod) :
    ∃ C, Join o.prod C x'.prod ∧ ∀ g₀ X Y, BigJoin (o.pool.part g₀) o.pool.slots X → Join X C Y →
      BigJoin (x'.pool.part g₀) x'.pool.slots Y := by
  classical
  set A := o.pool.slots.erase .rest with hA
  set Bs := (x'.pool.slots.erase .rest) \ A with hBs
  have hAx : ∀ i ∈ A, i ∈ x'.pool.slots ∧ ∀ g₀, x'.pool.part g₀ i = o.pool.part g₀ i := by
    intro i hi
    obtain ⟨hir, hi⟩ := Finset.mem_erase.1 hi
    cases i with
    | thr t =>
      obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 (Cfg.thr_mem_slots.1 hi)
      have hx : x'.pool.pool.val t = some e := by rw [hL.pool, he]; rfl
      exact ⟨Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hx), fun g₀ => by
        simp only [Cfg.part, hx, he]⟩
    | tok t =>
      obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 (Cfg.tok_mem_slots.1 hi)
      have hx : x'.pool.tok.val t = some e := by rw [hL.tok, he]; rfl
      exact ⟨Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some hx), fun g₀ => by
        simp only [Cfg.part, Cfg.tokPart, hx, he]⟩
    | lock ℓ =>
      have hℓ := Cfg.lock_mem_slots.1 hi
      have hP : ℓ ∉ Pc := fun h => Finset.disjoint_left.1 hPc h (Finset.mem_union_left _ hℓ)
      have hx : x'.pool.lk.val ℓ = o.pool.lk.val ℓ := by rw [hL.lk]; simp [hP]
      refine ⟨Cfg.lock_mem_slots.2 ?_, fun g₀ => by simp only [Cfg.part, hx]⟩
      rw [x'.pool.lk.hdom, hx]; exact (o.pool.lk.hdom ℓ).1 hℓ
    | ent a =>
      have ha := Cfg.ent_mem_slots.1 hi
      have hP : a ∉ Pc := fun h => Finset.disjoint_left.1 hPc h (Finset.mem_union_right _ ha)
      have hx : x'.pool.th.val a = o.pool.th.val a := by rw [hL.th]; simp [hP]
      refine ⟨Cfg.ent_mem_slots.2 ?_, fun g₀ => by simp only [Cfg.part, hx]⟩
      rw [x'.pool.th.hdom, hx]; exact (o.pool.th.hdom a).1 ha
    | out t =>
      refine ⟨Cfg.out_mem_slots.2 (by rw [hL.out]; exact Cfg.out_mem_slots.1 hi), fun g₀ => ?_⟩
      simp only [Cfg.part, hL.out]
    | rest => exact absurd rfl hir
    | env => exact ⟨Cfg.env_mem_slots, fun g₀ => rfl⟩
  have henvA : Slot.env ∈ A := Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩
  have hsplit : x'.pool.slots.erase .rest = A ∪ Bs := by
    rw [hBs, Finset.union_sdiff_of_subset]
    intro i hi
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hi).1, (hAx i hi).1⟩
  have hdisj : Disjoint A Bs := Finset.disjoint_sdiff
  have hBe : ∀ i ∈ Bs, ∀ g₀, x'.pool.part g₀ i = x'.pool.part gE i := by
    intro i hi g₀
    have : i ≠ .env := fun e => (Finset.mem_sdiff.1 hi).2 (e ▸ henvA)
    cases i <;> first | rfl | exact absurd rfl this
  -- the product before
  obtain ⟨R, hR, hRj⟩ := hL.prod.take Cfg.rest_mem_slots
  rw [hsplit] at hR
  obtain ⟨RA, C₀, hRA, hC₀, hRAC⟩ := hR.split hdisj
  obtain ⟨Ro, hRo, hRoj⟩ := ho.take Cfg.rest_mem_slots
  have hRA' : BigJoin (o.pool.part gE) A RA := hRA.congr fun i hi => (hAx i hi).2 gE
  obtain rfl : Ro = RA := hRo.func hRA'
  have hxr : x'.pool.part gE .rest = x'.pool.rest := rfl
  have hor : o.pool.part gE .rest = o.pool.rest := rfl
  rw [hxr] at hRj
  rw [hor] at hRoj
  obtain ⟨ac, bd, hac, hbd, hz⟩ := proof_join_4 hL.rest hRAC hRj
  obtain rfl : ac = o.prod := join_func hac hRoj
  refine ⟨bd, hz, fun g₀ X Y hX hY => ?_⟩
  obtain ⟨Ro', hRo', hX'⟩ := hX.take Cfg.rest_mem_slots
  have hor' : o.pool.part g₀ .rest = o.pool.rest := rfl
  rw [hor'] at hX'
  obtain ⟨u, w, hu, hw, hw'⟩ := proof_join_4 hX' hbd hY
  obtain rfl := join_func hu hL.rest
  refine BigJoin.of_take Cfg.rest_mem_slots ?_ hw'
  rw [hsplit]
  exact BigJoin.union hdisj (hRo'.congr fun i hi => ((hAx i hi).2 g₀).symm)
    (hC₀.congr fun i hi => (hBe i hi g₀).symm) hw

theorem LzSt.proof_shown_hdl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸} (h : n ∉ x.priv) :
    x.shown.2.1.val n = x.prod.2.1.val n := by
  show (if n ∈ x.priv then none else x.prod.2.1.val n) = _
  rw [ite_eq_right h]

theorem LzSt.proof_shown_cell_out {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    (h1 : n ∉ x.pool.lk.dom) (h2 : n ∉ x.priv) :
    x.shown.2.2.1.val n = x.prod.2.2.1.val n := by
  show (if n ∈ x.pool.lk.dom \ x.priv then
    (if n ∈ x.priv then none else x.prod.2.2.1.val n).map (fun c => c.setHeld true)
    else if n ∈ x.priv then none else x.prod.2.2.1.val n) = _
  rw [ite_eq_right (fun h => h1 (Finset.mem_sdiff.1 h).1), ite_eq_right h2]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

theorem BackInv.proof_park_sub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : Sub x.park x.prod := by
  obtain ⟨r₀, hr₀⟩ := hI.parkRest
  obtain ⟨Y₀, -, hY₀⟩ := hI.prodOk.take Cfg.rest_mem_slots
  exact Sub.trans ⟨r₀, hr₀⟩ ⟨Y₀, join_comm hY₀⟩

theorem BackInv.proof_fix_own {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) :
    (∀ ℓ, (bdPerm pre • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (bdPerm pre • ·)) ∧
      (∀ a, (bdPerm pre • x.pool).th.val a = (x.pool.th.val a).map (bdPerm pre • ·)) := by
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 hI.seenPool).1
  exact ⟨FMap.smul_val_fix fun ℓ hℓ => hP.fix (FMap.dom_subset_of_supports hTsupp.1 hℓ)
      (Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_left _ hℓ)),
    FMap.smul_val_fix fun a ha => hP.fix (FMap.dom_subset_of_supports hTsupp.2 ha)
      (Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_right _ ha))⟩

end

theorem BackTbl.proof_update {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {y x₁ : LzSt 𝔸 S W Fml Y Q} {σ' σ'' : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ y σ') (n : 𝔸) (hT : x₁.pool.toTbl = y.pool.toTbl) (hpriv : x₁.priv = y.priv)
    (hpark : x₁.park = y.park)
    (hlk : ∀ b, b ≠ n → σ₁.lk.val b = σ.lk.val b ∧ σ''.lk.val b = σ'.lk.val b)
    (hth : ∀ b, b ≠ n → σ₁.th.val b = σ.th.val b ∧ σ''.th.val b = σ'.th.val b)
    (hlkn : σ''.lk.val n =
      match (ρ • y.pool).lk.val n with
      | some e => if n ∈ y.priv ∨ e.2.isHeld = false then some e else σ₁.lk.val n
      | none => if n ∈ Pc ∨ n ∈ y.park.2.2.1.dom then none else σ₁.lk.val n)
    (hthn : σ''.th.val n =
      if n ∈ (ρ • y.pool).th.dom then
        (if n ∈ y.priv ∨ n ∈ σ₁.th.dom then (ρ • y.pool).th.val n else none)
      else if n ∈ Pc ∨ n ∈ y.park.2.1.dom then none else σ₁.th.val n) :
    BackTbl ρ Pc σ₁ x₁ σ'' := by
  have eT : (ρ • x₁.pool).toTbl = (ρ • y.pool).toTbl := by
    rw [Cfg.smul_toTbl, Cfg.smul_toTbl, hT]
  have eL : (ρ • x₁.pool).lk = (ρ • y.pool).lk := congrArg Tbl.lk eT
  have eH : (ρ • x₁.pool).th = (ρ • y.pool).th := congrArg Tbl.th eT
  have hdom : ∀ b, b ≠ n → (b ∈ σ₁.th.dom ↔ b ∈ σ.th.dom) := fun b hb => by
    rw [FMap.mem_dom_iff, FMap.mem_dom_iff, (hth b hb).1]
  refine ⟨fun ℓ => ?_, fun a => ?_⟩
  · have e1 : (ρ • x₁.pool).lk.val ℓ = (ρ • y.pool).lk.val ℓ := by rw [eL]
    simp only [e1, hpriv, hpark]
    by_cases hℓ : ℓ = n
    · subst hℓ
      exact hlkn
    · rw [(hlk ℓ hℓ).2, h.lk ℓ, (hlk ℓ hℓ).1]
  · simp only [eH, hpriv, hpark]
    by_cases ha : a = n
    · subst ha
      exact hthn
    · rw [(hth a ha).2, h.th a]
      simp only [(hth a ha).1, hdom a ha]

theorem proof_mem_tkn_hdl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {x : Part 𝔸 W Fml} {n : 𝔸} (h : n ∈ x.2.1.dom) : n ∈ tkn x := by
  unfold tkn
  simp [h]

theorem proof_mem_tkn_cell {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {x : Part 𝔸 W Fml} {n : 𝔸} (h : n ∈ x.2.2.1.dom) : n ∈ tkn x := by
  unfold tkn
  simp [h]

end SSA.V6807f849.SC.Pool
