module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackInvStep.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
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

private theorem tkn_emp : tkn (emp : Part 𝔸 W Fml) = ∅ := by
  rw [part_emp]
  rfl

private theorem tkn_join_eq {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn c = tkn a ∪ tkn b :=
  tk_join h

private theorem tkn_subset_supp (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p :=
  tk_subset_supp_part p

omit [NomSepAlg 𝔸 W] in
private theorem tkn_subset_supp_snd (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p.2 :=
  tk_subset_supp p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem tkn_eq_of_snd {p p' : Part 𝔸 W Fml} (h : p.2 = p'.2) : tkn p = tkn p' := by
  unfold tkn
  rw [h]

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem tkn_hdl (a : 𝔸) (φ : Fml) : tkn (hdl W a φ) = {a} := by
  simp [tkn, hdl]

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem tkn_cell (ℓ : 𝔸) (c : LCell Fml) : tkn (cell W ℓ c) = {ℓ} := by
  simp [tkn, cell]

private theorem tkn_lockE_part {s : Finset 𝔸} {e : LockE (Part 𝔸 W Fml)} (h : Supports (↑s : Set 𝔸) e) :
    tkn e.part ⊆ s := by
  cases e with
  | free r => exact (tkn_subset_supp r).trans (LockE.supp_of_free h)
  | held =>
    show tkn (emp : Part 𝔸 W Fml) ⊆ s
    rw [tkn_emp]
    exact Finset.empty_subset _

private theorem tkn_thrE_part {s : Finset 𝔸} {e : ThrE (Part 𝔸 W Fml)} (h : Supports (↑s : Set 𝔸) e) :
    tkn e.part ⊆ s := by
  cases e with
  | stopped r => exact (tkn_subset_supp r).trans (ThrE.supp_of_stopped h)
  | running =>
    show tkn (emp : Part 𝔸 W Fml) ⊆ s
    rw [tkn_emp]
    exact Finset.empty_subset _

omit [Infinite 𝔸] in
private theorem disj_add {s P V A D : Finset 𝔸} (h : Disjoint s (P ∪ V)) (hs : s ⊆ D)
    (hA : Disjoint A D) : Disjoint s (P ∪ A ∪ V) := by
  rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨(Finset.disjoint_union_right.1 h).1, (hA.mono_right hs).symm⟩,
    (Finset.disjoint_union_right.1 h).2⟩

omit [Infinite 𝔸] in
private theorem disj_add2 {s P A D : Finset 𝔸} (h : Disjoint s P) (hs : s ⊆ D)
    (hA : Disjoint A D) : Disjoint s (P ∪ A) :=
  Finset.disjoint_union_right.2 ⟨h, (hA.mono_right hs).symm⟩

private theorem ojoin_some {β : Type*} [Cell β] {a : β} {y z : Option β} (h : OJoin (some a) y z) :
    ∃ c, z = some c := by
  cases y with
  | none => exact ⟨a, OJoin.none_right_iff.1 h⟩
  | some b =>
    obtain ⟨c, -, rfl⟩ := OJoin.some_some_iff.1 h
    exact ⟨c, rfl⟩

private theorem ojoin_held {a : LCell Fml} {y z : Option (LCell Fml)} (h : OJoin (some a) y z) :
    ∃ c, z = some c ∧ (a.held = true → c.held = true) := by
  cases y with
  | none => exact ⟨a, OJoin.none_right_iff.1 h, id⟩
  | some b =>
    obtain ⟨c, hc, rfl⟩ := OJoin.some_some_iff.1 h
    obtain ⟨-, -, -, -, h5⟩ := LCell.cjoin_iff.1 hc
    exact ⟨c, rfl, fun ha => by rw [h5, ha, Bool.true_or]⟩

private theorem ojoin_full {s : Bool} {R : Fml} {y z : Option (LCell Fml)}
    (h : OJoin (some (LCell.full s R)) y z) : z = some (LCell.full s R) := by
  cases y with
  | none => exact OJoin.none_right_iff.1 h
  | some b =>
    obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h
    exact absurd (Cell.cjoin_comm hc) LCell.not_cjoin_full

private theorem ojoin_excl {a : Excl Fml} {y z : Option (Excl Fml)} (h : OJoin (some a) y z) :
    z = some a := by
  cases y with
  | none => exact OJoin.none_right_iff.1 h
  | some b =>
    obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h
    exact absurd hc Excl.not_cjoin

private theorem hdls_at {a b c : Part 𝔸 W Fml} (h : Join a b c) (n : 𝔸) :
    OJoin (a.2.1.val n) (b.2.1.val n) (c.2.1.val n) :=
  FMap.join_iff.1 (part_join_iff.1 h).2.1 n

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem fit_env_join {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hfit : FitsAt sem σ g z) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) : ∃ e E : Part 𝔸 W Fml, Join g e E ∧ Join p E z := by
  obtain ⟨e, E, -, hgE, -, hpE⟩ := hfit.prod.take2 (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
    Cfg.env_mem_slots (by simp)
  rw [Cfg.part_thr_of ht] at hpE
  exact ⟨e, E, hgE, hpE⟩

private theorem clash_held {p g e E z : Part 𝔸 W Fml} (h1 : Join g e E) (h2 : Join p E z) {ℓ : 𝔸}
    {c₁ c₂ : LCell Fml} (hp : p.2.2.1.val ℓ = some c₁) (hg : g.2.2.1.val ℓ = some c₂)
    (hc₁ : c₁.held = true) (hc₂ : c₂.held = true) : False := by
  have k1 := cells_at h1 ℓ
  rw [hg] at k1
  obtain ⟨c₃, hc₃, hh₃⟩ := ojoin_held k1
  have k2 := cells_at h2 ℓ
  rw [hp, hc₃] at k2
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 k2
  exact (LCell.cjoin_iff.1 hc).2.2.2.1 ⟨hc₁, hh₃ hc₂⟩

private theorem clash_full {p g e E z : Part 𝔸 W Fml} (h1 : Join g e E) (h2 : Join p E z) {ℓ : 𝔸}
    {c₁ : LCell Fml} {s : Bool} {R : Fml} (hp : p.2.2.1.val ℓ = some c₁)
    (hg : g.2.2.1.val ℓ = some (LCell.full s R)) : False := by
  have k1 := cells_at h1 ℓ
  rw [hg] at k1
  have k2 := cells_at h2 ℓ
  rw [hp, ojoin_full k1] at k2
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 k2
  exact LCell.not_cjoin_full hc

private theorem clash_hdl {p g e E z : Part 𝔸 W Fml} (h1 : Join g e E) (h2 : Join p E z) {a : 𝔸}
    {h₁ h₂ : Excl Fml} (hp : p.2.1.val a = some h₁) (hg : g.2.1.val a = some h₂) : False := by
  have k1 := hdls_at h1 a
  rw [hg] at k1
  have k2 := hdls_at h2 a
  rw [hp, ojoin_excl k1] at k2
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 k2
  exact Excl.not_cjoin hc

private theorem cell_of_join {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) :
    ∃ c, p.2.2.1.val ℓ = some c ∧ (cl.held = true → c.held = true) := by
  have k := cells_at h ℓ
  have e : (cell W ℓ cl : Part 𝔸 W Fml).2.2.1.val ℓ = some cl := FMap.val_single_self ℓ cl
  rw [e] at k
  exact ojoin_held (OJoin.comm k)

private theorem hdl_of_join {p₀ p : Part 𝔸 W Fml} {a : 𝔸} {φ : Fml} (h : Join p₀ (hdl W a φ) p) :
    ∃ h', p.2.1.val a = some h' := by
  have k := hdls_at h a
  have e : (hdl W a φ : Part 𝔸 W Fml).2.1.val a = some ⟨φ⟩ := FMap.val_single_self a _
  rw [e] at k
  exact ⟨_, ojoin_excl (OJoin.comm k)⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {Q : Type u} [MulAction (FinPerm 𝔸) Q]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) Q] in
private theorem LzSt.shown_hdl (x : LzSt 𝔸 S W Fml Y Q) {a : 𝔸} (ha : a ∉ x.priv) :
    x.shown.2.1.val a = x.prod.2.1.val a := by
  show (if a ∈ x.priv then none else x.prod.2.1.val a) = _
  rw [ite_eq_right ha]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) Q] in
private theorem LzSt.shown_cell_out (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸} (h1 : n ∉ x.pool.lk.dom)
    (h2 : n ∉ x.priv) : x.shown.2.2.1.val n = x.prod.2.2.1.val n := by
  show (if n ∈ x.pool.lk.dom \ x.priv then
    (if n ∈ x.priv then none else x.prod.2.2.1.val n).map (fun c => c.setHeld true)
    else if n ∈ x.priv then none else x.prod.2.2.1.val n) = _
  rw [ite_eq_right (fun h => h1 (Finset.mem_sdiff.1 h).1), ite_eq_right h2]

private theorem BackInv.rest_join {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : ∃ r, Join x.pool.rest r x.prod := by
  obtain ⟨r, -, hr⟩ := hI.prodOk.take Cfg.rest_mem_slots
  exact ⟨r, hr⟩

private theorem BackInv.park_hdl {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) {a : 𝔸} (ha : a ∈ x.park.2.1.dom) :
    ∃ h, x.shown.2.1.val a = some h := by
  obtain ⟨h, hh⟩ := FMap.mem_dom_iff.1 ha
  obtain ⟨r₀, hr₀⟩ := hI.parkRest
  obtain ⟨r, hr⟩ := hI.rest_join
  have k1 := hdls_at hr₀ a
  rw [hh] at k1
  have k2 := hdls_at hr a
  rw [ojoin_excl (OJoin.comm k1)] at k2
  have hap : a ∉ x.priv := fun h' => Finset.disjoint_left.1 hI.parkPriv
    (Finset.mem_union_left _ (Finset.mem_union_left _ ha)) h'
  exact ⟨h, by rw [LzSt.shown_hdl x hap, ojoin_excl k2]⟩

private theorem BackInv.park_cell {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) {ℓ : 𝔸} (hℓ : ℓ ∈ x.park.2.2.1.dom) :
    ∃ R, x.shown.2.2.1.val ℓ = some (LCell.full true R) := by
  obtain ⟨R, hR⟩ := hI.parkLk ℓ hℓ
  obtain ⟨r₀, hr₀⟩ := hI.parkRest
  obtain ⟨r, hr⟩ := hI.rest_join
  have k1 := cells_at hr₀ ℓ
  rw [hR] at k1
  have k2 := cells_at hr ℓ
  rw [ojoin_full (OJoin.comm k1)] at k2
  have hap : ℓ ∉ x.priv := fun h' => Finset.disjoint_left.1 hI.parkPriv
    (Finset.mem_union_left _ (Finset.mem_union_right _ hℓ)) h'
  exact ⟨R, by rw [LzSt.shown_cell_out x (hI.deadLk ℓ hℓ).1 hap, ojoin_full k2]⟩

private theorem BackInv.copy_cell {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (h1 : x.pool.lk.val ℓ = some (R, .free r)) (h2 : ℓ ∉ x.priv) :
    ∃ c, x.shown.2.2.1.val ℓ = some c ∧ c.held = true := by
  obtain ⟨cl, hcl, -⟩ := hI.cpFree ℓ R r h1 h2
  exact ⟨cl.setHeld true, by rw [LzSt.shown_cell x (FMap.mem_dom_of_eq_some h1) h2, hcl]; rfl, rfl⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

private theorem backInv_of_at (hF : TokNamed sem) {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸}
    {D D' B A Cl Ct : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE)
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDx : Supports (↑D : Set 𝔸) x)
    (hBD : Disjoint B D) (hDD : D ⊆ D') (hBD' : B ⊆ D')
    (hA : A = (σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom)) (hAB : A ⊆ B)
    (hlk : ∀ ℓ, ℓ ∉ Cl → σ₁.lk.val ℓ = σ.lk.val ℓ)
    (hth : ∀ a, a ∉ Ct → σ₁.th.val a = σ.th.val a)
    (hpool : σ₁.pool.dom ⊆ σ.pool.dom ∪ B)
    (htok : ∀ a φ, σ₁.tok.val a = some φ → σ.tok.val a = some φ ∨ a ∈ A)
    (hconf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) σ₁ ∧ Disjoint s (x.wait ∪ x.env.free))
    (hcpLk : ∀ n ∈ Cl, ∀ R r, x.pool.lk.val n = some (R, .free r) → n ∉ x.priv →
      σ₁.lk.val n = some (R, .held))
    (hdeadLk : ∀ n ∈ Cl, n ∈ x.park.2.2.1.dom → ∃ R, σ₁.lk.val n = some (R, .held))
    (htsLk : ∀ n ∈ Cl, n ∉ gh.Pc ∪ A → ∀ R e, σ₁.lk.val n = some (R, e) →
      Disjoint (tkn e.part) (gh.Pc ∪ A ∪ x.env.priv) ∧ ∀ p ∈ sem R, Disjoint (tkn p) (gh.Pc ∪ A))
    (htsLkOld : ∀ n ∈ Cl, ∀ R e, σ₁.lk.val n = some (R, e) → Disjoint (tkn e.part) x.env.priv)
    (hcpTh : ∀ n ∈ Ct, ∀ φ p, x.pool.th.val n = some (φ, .stopped p) → n ∉ x.priv →
      σ₁.th.val n = none ∨ σ₁.th.val n = some (φ, .running))
    (hdeadTh : ∀ n ∈ Ct, n ∈ x.park.2.1.dom → ∃ φ, σ₁.th.val n = some (φ, .running))
    (htsTh : ∀ n ∈ Ct, n ∉ gh.Pc ∪ A → ∀ φ e, σ₁.th.val n = some (φ, e) →
      Disjoint (tkn e.part) (gh.Pc ∪ A ∪ x.env.priv))
    (htsThOld : ∀ n ∈ Ct, ∀ φ e, σ₁.th.val n = some (φ, e) → Disjoint (tkn e.part) x.env.priv)
    (htsOld : ∀ s c p, σ₁.pool.val s = some (c, p) → Disjoint (tkn p) x.env.priv) :
    BackInv sem own G (gh.made A) D' σ₁ x gL gE := by
  obtain ⟨hDpool, hDprod, hDenv, hDwait, hDpriv, -, -, hDpark⟩ := LzSt.supports_iff.1 hDx
  obtain ⟨hDopool, -, -, hDofree, hDopriv⟩ := LibSt.supports_iff.1 hDenv
  have hAD : Disjoint A D := hBD.mono_left hAB
  have hnA : ∀ {a}, a ∈ D → a ∉ A := fun h h' => Finset.disjoint_left.1 hAD h' h
  have hnB : ∀ {a}, a ∈ D → a ∉ B := fun h h' => Finset.disjoint_left.1 hBD h' h
  have hdom : σ₁.lk.dom ∪ σ₁.th.dom ⊆ σ.lk.dom ∪ σ.th.dom ∪ A := by
    intro a ha
    by_cases h : a ∈ σ.lk.dom ∪ σ.th.dom
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hA ▸ Finset.mem_sdiff.2 ⟨ha, h⟩)
  have hTσ := Tbl.supports_iff.1 (Cfg.supports_tbl hDσ)
  have hσdom : σ.lk.dom ∪ σ.th.dom ⊆ D := Finset.union_subset (FMap.dom_subset_of_supports hTσ.1)
    (FMap.dom_subset_of_supports hTσ.2)
  have hTx := Tbl.supports_iff.1 (Cfg.supports_tbl hDpool)
  have hTo := Tbl.supports_iff.1 (Cfg.supports_tbl hDopool)
  have hxlk : x.pool.lk.dom ⊆ D := FMap.dom_subset_of_supports hTx.1
  have hxth : x.pool.th.dom ⊆ D := FMap.dom_subset_of_supports hTx.2
  have hpk : tkn x.park ⊆ D := tkn_subset_of_supports hDpark
  have hpk1 : x.park.2.1.dom ⊆ D := fun a ha =>
    hpk (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  have hpk2 : x.park.2.2.1.dom ⊆ D := fun a ha =>
    hpk (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  have hopool : x.env.pool.pool.dom ⊆ D :=
    Finset.subset_union_left.trans (Cfg.ids_subset hDopool)
  have hpool' : ∀ {a}, a ∈ D → a ∈ σ₁.pool.dom → a ∈ σ.pool.dom := fun h h' =>
    (Finset.mem_union.1 (hpool h')).resolve_right (hnB h)
  have hdom' : ∀ {a}, a ∈ D → a ∈ σ₁.lk.dom ∪ σ₁.th.dom → a ∈ σ.lk.dom ∪ σ.th.dom :=
    fun h h' =>
    (Finset.mem_union.1 (hdom h')).resolve_right (hnA h)
  have libThr : Disjoint x.env.pool.pool.dom σ₁.pool.dom := Finset.disjoint_left.2 fun a ha ha' =>
    Finset.disjoint_left.1 hI.libThr ha (hpool' (hopool ha) ha')
  have privThr : Disjoint x.priv σ₁.pool.dom := Finset.disjoint_left.2 fun a ha ha' =>
    Finset.disjoint_left.1 hI.privThr ha (hpool' (hDpriv ha) ha')
  have cpLk : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      σ₁.lk.val ℓ = some (R, .held) := by
    intro ℓ R r h1 h2
    by_cases hn : ℓ ∈ Cl
    · exact hcpLk ℓ hn R r h1 h2
    · rw [hlk ℓ hn]
      exact hI.cpLk ℓ R r h1 h2
  have deadLk : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ∉ x.pool.lk.dom ∧
      ∃ R, σ₁.lk.val ℓ = some (R, .held) := by
    intro ℓ hℓ
    obtain ⟨h1, R, h2⟩ := hI.deadLk ℓ hℓ
    refine ⟨h1, ?_⟩
    by_cases hn : ℓ ∈ Cl
    · exact hdeadLk ℓ hn hℓ
    · exact ⟨R, (hlk ℓ hn).trans h2⟩
  have cpTh : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σ₁.pool.dom ∧ a ∉ x.pool.pool.dom ∧
      ∃ φ p, x.pool.th.val a = some (φ, .stopped p) ∧
        (σ₁.th.val a = none ∨ σ₁.th.val a = some (φ, .running)) := by
    intro a ha hp
    obtain ⟨h1, h2, φ, p, h3, h4⟩ := hI.cpTh a ha hp
    refine ⟨fun h => h1 (hpool' (hxth ha) h), h2, φ, p, h3, ?_⟩
    by_cases hn : a ∈ Ct
    · exact hcpTh a hn φ p h3 hp
    · rw [hth a hn]
      exact h4
  have deadTh : ∀ a ∈ x.park.2.1.dom, a ∉ x.pool.th.dom ∧
      ∃ φ, σ₁.th.val a = some (φ, .running) := by
    intro a ha
    obtain ⟨h1, φ, h2⟩ := hI.deadTh a ha
    refine ⟨h1, ?_⟩
    by_cases hn : a ∈ Ct
    · exact hdeadTh a hn ha
    · exact ⟨φ, (hth a hn).trans h2⟩
  have deadThr : ∀ a ∈ x.park.2.1.dom, a ∉ σ₁.pool.dom ∧ a ∉ x.pool.pool.dom := by
    intro a ha
    obtain ⟨h1, h2⟩ := hI.deadThr a ha
    exact ⟨fun h => h1 (hpool' (hpk1 ha) h), h2⟩
  have privApart : Disjoint x.priv (σ₁.lk.dom ∪ σ₁.th.dom) := Finset.disjoint_left.2 fun a ha ha' =>
    Finset.disjoint_left.1 hI.privApart ha (hdom' (hDpriv ha) ha')
  have libPrivApart : Disjoint x.env.priv (σ₁.lk.dom ∪ σ₁.th.dom) :=
    Finset.disjoint_left.2 fun a ha ha' =>
      Finset.disjoint_left.1 hI.libPrivApart ha (hdom' (hDopriv ha) ha')
  have pcFree : Disjoint (gh.Pc ∪ A) (x.wait ∪ x.env.free) :=
    Finset.disjoint_union_left.2 ⟨hI.pcFree, hAD.mono_right (Finset.union_subset hDwait hDofree)⟩
  have pcD : gh.Pc ∪ A ⊆ D' := Finset.union_subset (hI.pcD.trans hDD) (hAB.trans hBD')
  have pcApart : Disjoint (gh.Pc ∪ A) (x.pool.lk.dom ∪ x.pool.th.dom ∪ x.priv ∪
      x.env.pool.lk.dom ∪ x.env.pool.th.dom ∪ x.env.priv) := by
    refine Finset.disjoint_union_left.2 ⟨hI.pcApart, hAD.mono_right ?_⟩
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset hxlk hxth) hDpriv) (FMap.dom_subset_of_supports hTo.1))
      (FMap.dom_subset_of_supports hTo.2)) hDopriv
  have tokOut : ∀ a, a ∉ gh.Pc ∪ A → ∀ φ, σ₁.tok.val a = some φ →
      Disjoint (supp φ) (gh.Pc ∪ A) := by
    intro a ha φ hφ
    rcases htok a φ hφ with h | h
    · exact disj_add2 (hI.tokOut a (fun h' => ha (Finset.mem_union_left _ h')) φ h)
        (Cfg.supports_tok hDσ h).2 hAD
    · exact absurd (Finset.mem_union_right _ h) ha
  have tsLkOut : ∀ ℓ, ℓ ∉ gh.Pc ∪ A → ∀ R e, σ₁.lk.val ℓ = some (R, e) →
      Disjoint (tkn e.part) (gh.Pc ∪ A ∪ x.env.priv) ∧
        ∀ p ∈ sem R, Disjoint (tkn p) (gh.Pc ∪ A) := by
    intro ℓ hℓ R e he
    by_cases hn : ℓ ∈ Cl
    · exact htsLk ℓ hn hℓ R e he
    · rw [hlk ℓ hn] at he
      obtain ⟨h1, h2⟩ := hI.tsLkOut ℓ (fun h' => hℓ (Finset.mem_union_left _ h')) R e he
      obtain ⟨-, hRD, heD⟩ := Tbl.supports_lk (Cfg.supports_tbl hDσ) he
      exact ⟨disj_add h1 (tkn_lockE_part heD) hAD, fun p hp =>
        disj_add2 (h2 p hp) ((tkn_subset_supp_snd p).trans ((hF R p hp).trans hRD)) hAD⟩
  have tsThOut : ∀ a, a ∉ gh.Pc ∪ A → ∀ φ e, σ₁.th.val a = some (φ, e) →
      Disjoint (tkn e.part) (gh.Pc ∪ A ∪ x.env.priv) := by
    intro a ha φ e he
    by_cases hn : a ∈ Ct
    · exact htsTh a hn ha φ e he
    · rw [hth a hn] at he
      obtain ⟨-, -, heD⟩ := Tbl.supports_th (Cfg.supports_tbl hDσ) he
      exact disj_add (hI.tsThOut a (fun h' => ha (Finset.mem_union_left _ h')) φ e he)
        (tkn_thrE_part heD) hAD
  have tsEnv : Disjoint (tkn x.prod) (gh.Pc ∪ A ∪ x.env.priv) :=
    disj_add hI.tsEnv (tkn_subset_of_supports hDprod) hAD
  have tsLkOld : ∀ ℓ R e, σ₁.lk.val ℓ = some (R, e) → Disjoint (tkn e.part) x.env.priv := by
    intro ℓ R e he
    by_cases hn : ℓ ∈ Cl
    · exact htsLkOld ℓ hn R e he
    · rw [hlk ℓ hn] at he
      exact hI.tsLkOld ℓ R e he
  have tsThOld : ∀ a φ e, σ₁.th.val a = some (φ, e) → Disjoint (tkn e.part) x.env.priv := by
    intro a φ e he
    by_cases hn : a ∈ Ct
    · exact htsThOld a hn φ e he
    · rw [hth a hn] at he
      exact hI.tsThOld a φ e he
  have restThr : Disjoint x.pool.pool.dom (σ₁.pool.dom ∪ x.wait) := by
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have haD : a ∈ D := (Finset.subset_union_left.trans (Cfg.ids_subset hDpool)) ha
    rcases Finset.mem_union.1 ha' with h | h
    · exact Finset.disjoint_left.1 hI.restThr ha (Finset.mem_union_left _ (hpool' haD h))
    · exact Finset.disjoint_left.1 hI.restThr ha (Finset.mem_union_right _ h)
  have libTok : Disjoint σ₁.tok.dom (x.env.pool.pool.dom ∪ x.env.pool.out.dom) := by
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨φ, hφ⟩ := FMap.mem_dom_iff.1 ha
    rcases htok a φ hφ with h | h
    · exact Finset.disjoint_left.1 hI.libTok (FMap.mem_dom_of_eq_some h) ha'
    · exact hnA (Cfg.ids_subset hDopool ha') h
  have libPrivThr : Disjoint x.env.priv σ₁.pool.dom := Finset.disjoint_left.2 fun a ha ha' =>
    Finset.disjoint_left.1 hI.libPrivThr ha (hpool' (hDopriv ha) ha')
  exact { hI with
    restThr := restThr, libTok := libTok, libPrivThr := libPrivThr, libThr := libThr, seenD := hI.seenD.trans hDD,
    conf := hconf, cpLk := cpLk, deadLk := deadLk,
    cpTh := cpTh, deadTh := deadTh, deadThr := deadThr, privApart := privApart,
    libPrivApart := libPrivApart, pcFree := pcFree, pcD := pcD, pcApart := pcApart,
    tokOut := tokOut, tsLkOut := tsLkOut, tsThOut := tsThOut, tsOld := htsOld, tsEnv := tsEnv,
    privThr := privThr, tsLkOld := tsLkOld, tsThOld := tsThOld }

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem setThr_val {X : Type u} {σ : Cfg 𝔸 S W Fml X} {t s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 W Fml} (h : (σ.setThr t c p).pool.val s = some (c', p')) :
    (s = t ∧ c' = c ∧ p' = p) ∨ (s ≠ t ∧ σ.pool.val s = some (c', p')) := by
  by_cases hs : s = t
  · subst hs
    have e : (σ.setThr s c p).pool.val s = some (c, p) := FMap.val_insert_self _ _ _
    rw [e] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · have e : (σ.setThr t c p).pool.val s = σ.pool.val s := FMap.val_insert_of_ne _ hs _
    rw [e] at h
    exact Or.inr ⟨hs, h⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem dropThr_val {X : Type u} {σ : Cfg 𝔸 S W Fml X} {t s : 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p' : Part 𝔸 W Fml} (h : (σ.dropThr t).pool.val s = some (c', p')) :
    s ≠ t ∧ σ.pool.val s = some (c', p') := by
  by_cases hs : s = t
  · subst hs
    have e : (σ.dropThr s).pool.val s = none := FMap.val_erase_self _ _
    rw [e] at h
    exact absurd h (by simp)
  · have e : (σ.dropThr t).pool.val s = σ.pool.val s := FMap.val_erase_of_ne _ hs
    rw [e] at h
    exact ⟨hs, h⟩

omit [Infinite 𝔸] in
private theorem disj_empty {s P V A : Finset 𝔸} (h : Disjoint s (P ∪ V)) (hA : A ⊆ ∅) :
    Disjoint s (P ∪ A ∪ V) :=
  disj_add h (subset_refl s) (Finset.disjoint_of_subset_left hA (Finset.disjoint_empty_left _))

omit [Infinite 𝔸] in
private theorem disj_empty2 {s P A : Finset 𝔸} (h : Disjoint s P) (hA : A ⊆ ∅) : Disjoint s (P ∪ A) :=
  disj_add2 h (subset_refl s) (Finset.disjoint_of_subset_left hA (Finset.disjoint_empty_left _))

omit [Infinite 𝔸] in
private theorem sdiff_empty_of {A₁ A₀ : Finset 𝔸} (h : A₁ ⊆ A₀) : A₁ \ A₀ ⊆ ∅ := fun _ ha =>
  absurd (h (Finset.mem_sdiff.1 ha).1) (Finset.mem_sdiff.1 ha).2

omit [Infinite 𝔸] in
private theorem disj_of_sub {s s₁ s₂ V : Finset 𝔸} (h : s ⊆ s₁ ∪ s₂) (h₁ : Disjoint s₁ V)
    (h₂ : Disjoint s₂ V) : Disjoint s V :=
  Finset.disjoint_of_subset_left h (Finset.disjoint_union_left.2 ⟨h₁, h₂⟩)

theorem proof_backInv_step (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    (hI : BackInvAt M sem E own G Rs ((D, σ, q), gh))
    (hK : Known (Env.lazyOf M sem E G Rs) D σ q) (hsafe : SafeActs M σ)
    (hsh : ShownAt M sem E G Rs q)
    (hfit : FitsAt sem σ ((Env.lazyOf M sem E G Rs).part q) z)
    (hst : Step M sem σ ((Env.lazyOf M sem E G Rs).part q) t B N σ₁)
    (hd : Disjoint B (D ∪ supp z.1)) (_hout : σ.out = FMap.empty) (hout₁ : σ₁.out = FMap.empty) :
    BackInvAt M sem E own G Rs ((D ∪ N ∪ supp z.1, σ₁, q),
      gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom))) := by
  unfold BackInvAt at hI ⊢
  dsimp only at hI ⊢
  have hDx : Supports (X := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (↑D : Set 𝔸) (lzOf q) :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
  have hDσ := hK.pool
  obtain ⟨hDpool, -, hDenv, hDwait, -, -, -, hDpark⟩ := LzSt.supports_iff.1 hDx
  obtain ⟨-, -, -, hDofree, hDopriv⟩ := LibSt.supports_iff.1 hDenv
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hnB : ∀ {a}, a ∈ B → a ∉ D := fun h h' => Finset.disjoint_left.1 hBD h h'
  have hDD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hBD' : B ⊆ D ∪ N ∪ supp z.1 :=
    hst.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have hconf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) σ₁ ∧
      Disjoint s ((lzOf q).wait ∪ (lzOf q).env.free) := by
    obtain ⟨s₀, hs₀, hs₀d⟩ := hI.conf
    refine ⟨s₀ ∪ B, hst.supports_made H.w1 H.noInv H.pers hs₀ fun k v κ p h =>
      ⟨hsafe t k v κ p h, hBD.mono_right (supp_subset (Tree.supports_node_arg
        (S := thrSigF 𝔸 Fml S) (k := Sum.inl k) (Cfg.supports_thr hDσ h).2.1))⟩,
      Finset.disjoint_union_left.2 ⟨hs₀d, hBD.mono_right (Finset.union_subset hDwait hDofree)⟩⟩
  have hTσ := Tbl.supports_iff.1 (Cfg.supports_tbl hDσ)
  have hσlk : σ.lk.dom ⊆ D := FMap.dom_subset_of_supports hTσ.1
  have hσth : σ.th.dom ⊆ D := FMap.dom_subset_of_supports hTσ.2
  have hTx := Tbl.supports_iff.1 (Cfg.supports_tbl hDpool)
  have hxlk : (lzOf q).pool.lk.dom ⊆ D := FMap.dom_subset_of_supports hTx.1
  have hxth : (lzOf q).pool.th.dom ⊆ D := FMap.dom_subset_of_supports hTx.2
  have hpk : tkn (lzOf q).park ⊆ D := tkn_subset_of_supports hDpark
  have hpk1 : (lzOf q).park.2.1.dom ⊆ D := fun a ha =>
    hpk (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  have hpk2 : (lzOf q).park.2.2.1.dom ⊆ D := fun a ha =>
    hpk (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  have hE : ∀ {P : 𝔸 → Prop} (n : 𝔸), n ∈ (∅ : Finset 𝔸) → P n := fun n hn =>
    (Finset.notMem_empty n hn).elim
  unfold ShownAt at hsh
  generalize (Env.lazyOf M sem E G Rs).part q = g at hfit hst hsh
  cases hst with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    have htm := FMap.mem_dom_of_eq_some ht
    refine backInv_of_at (Cl := ∅) (Ct := ∅) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl
      (fun a ha => absurd (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 ha).2)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_ (fun a φ h => Or.inl h) hconf
      hE hE hE
      hE hE hE
      hE hE ?_
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_union_left _ htm
      · exact Finset.mem_union_left _ ha
    · intro s c p' hs
      rcases setThr_val hs with ⟨rfl, -, rfl⟩ | ⟨-, hs⟩
      · rw [tkn_eq_of_snd (p := (h', p.2)) (p' := p) rfl]
        exact hI.tsOld s _ p ht
      · exact hI.tsOld s c p' hs
  | ret ht =>
    exfalso
    have := congrArg (fun m => m.val t) hout₁
    simp [Cfg.putOut] at this
  | @stop κ p Q ht htok hth hp =>
    have htm := FMap.mem_dom_of_eq_some ht
    have htd := FMap.mem_dom_of_eq_some hth
    have hA0 : ((((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).lk.dom ∪
        (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).th.dom) \
        (σ.lk.dom ∪ σ.th.dom) ⊆ ∅ := by
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      simp only [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl, Tbl.thIns, FMap.dom_insert,
        Finset.mem_union, Finset.mem_insert, not_or] at h1 h2
      rcases h1 with h | rfl | h
      · exact absurd h h2.1
      · exact absurd htd h2.2
      · exact absurd h h2.2
    have hval : (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).th.val t =
        some (Q, .stopped p) := FMap.val_insert_self _ _ _
    refine backInv_of_at (Cl := ∅) (Ct := {t}) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl hA0
      (fun _ _ => rfl) (fun a ha => FMap.val_insert_of_ne _ (Finset.notMem_singleton.1 ha) _) ?_ ?_
      hconf
      hE hE hE
      hE ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_union_left _ (Finset.mem_of_mem_erase ha)
    · intro a φ h
      left
      by_cases hat : a = t
      · subst hat
        exact absurd h (by simp [Cfg.dropTok])
      · exact (FMap.val_erase_of_ne _ hat).symm.trans h
    · intro n hn φ p' h1 h2
      rw [Finset.mem_singleton.1 hn] at h1 h2
      exact absurd htm (hI.cpTh t (FMap.mem_dom_of_eq_some h1) h2).1
    · intro n hn h
      rw [Finset.mem_singleton.1 hn] at h
      exact absurd htm (hI.deadThr t h).1
    · intro n hn hnP φ e he
      rw [Finset.mem_singleton.1 hn] at hnP he
      rw [hval] at he
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      have hP : t ∉ gh.Pc := fun h => hnP (Finset.mem_union_left _ h)
      refine disj_empty (Finset.disjoint_union_right.2 ⟨?_, hI.tsOld t _ p ht⟩) hA0
      exact Finset.disjoint_of_subset_left ((tkn_subset_supp_snd p).trans (H.tokNamed Q p hp))
        (hI.tokOut t hP Q htok)
    · intro n hn φ e he
      rw [Finset.mem_singleton.1 hn, hval] at he
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact hI.tsOld t _ p ht
    · intro s c p' hs
      exact hI.tsOld s c p' (dropThr_val hs).2
  | @stopRest κ p r' Q ht htok hp hth hjr =>
    refine backInv_of_at (Cl := ∅) (Ct := ∅) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl
      (fun a ha => absurd (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 ha).2)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ hconf
      hE hE hE
      hE hE hE
      hE hE ?_
    · intro a ha
      exact Finset.mem_union_left _ (Finset.mem_of_mem_erase ha)
    · intro a φ h
      left
      by_cases hat : a = t
      · subst hat
        exact absurd h (by simp [Cfg.dropTok])
      · exact (FMap.val_erase_of_ne _ hat).symm.trans h
    · intro s c p' hs
      exact hI.tsOld s c p' (dropThr_val hs).2
  | @join a κ p pq p' T' ht htact =>
    cases htact with
    | join _ Q _ hj1 htha hj2 =>
    have htm := FMap.mem_dom_of_eq_some ht
    obtain ⟨e, Ej, hgE, hpE⟩ := fit_env_join hfit ht
    refine backInv_of_at (Cl := ∅) (Ct := {a}) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl ?_
      (fun _ _ => rfl) (fun b hb => FMap.val_erase_of_ne _ (Finset.notMem_singleton.1 hb)) ?_
      (fun a φ h => Or.inl h) hconf hE hE hE hE ?_ ?_ ?_ ?_ ?_
    · refine sdiff_empty_of fun b hb => ?_
      simp only [Cfg.setThr, Cfg.withTbl, Tbl.thDel, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at hb ⊢
      tauto
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Finset.mem_union_left _ htm
      · exact Finset.mem_union_left _ hb
    · intro n hn φ p₁ h1 h2
      rw [Finset.mem_singleton.1 hn]
      exact Or.inl (FMap.val_erase_self _ _)
    · intro n hn h
      rw [Finset.mem_singleton.1 hn] at h
      obtain ⟨hh, hhv⟩ := hI.park_hdl h
      obtain ⟨h₁, hh₁⟩ := hdl_of_join hj1
      exact (clash_hdl hgE hpE hh₁ (by rw [congrArg Prod.fst hsh]; exact hhv)).elim
    · intro n hn _ φ e he
      rw [Finset.mem_singleton.1 hn] at he
      exact absurd he (by simp [Cfg.setThr, Cfg.withTbl, Tbl.thDel])
    · intro n hn φ e he
      rw [Finset.mem_singleton.1 hn] at he
      exact absurd he (by simp [Cfg.setThr, Cfg.withTbl, Tbl.thDel])
    · intro s c p₁ hs
      rcases setThr_val hs with ⟨rfl, -, rfl⟩ | ⟨-, hs⟩
      · rw [tkn_join_eq hj2]
        exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left (tkn_subset_of_join hj1)
          (hI.tsOld s _ p ht), hI.tsThOld _ Q (.stopped _) htha⟩
      · exact hI.tsOld s c p₁ hs
  | @detach a κ p p' T' ht htact =>
    cases htact with
    | detach _ Q e₀ hj hemp htha he0 =>
    have htm := FMap.mem_dom_of_eq_some ht
    obtain ⟨e, Ej, hgE, hpE⟩ := fit_env_join hfit ht
    refine backInv_of_at (Cl := ∅) (Ct := {a}) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl ?_
      (fun _ _ => rfl) (fun b hb => FMap.val_erase_of_ne _ (Finset.notMem_singleton.1 hb)) ?_
      (fun a φ h => Or.inl h) hconf hE hE hE hE ?_ ?_ ?_ ?_ ?_
    · refine sdiff_empty_of fun b hb => ?_
      simp only [Cfg.setThr, Cfg.withTbl, Tbl.thDel, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at hb ⊢
      tauto
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Finset.mem_union_left _ htm
      · exact Finset.mem_union_left _ hb
    · intro n hn φ p₁ h1 h2
      rw [Finset.mem_singleton.1 hn]
      exact Or.inl (FMap.val_erase_self _ _)
    · intro n hn h
      rw [Finset.mem_singleton.1 hn] at h
      obtain ⟨hh, hhv⟩ := hI.park_hdl h
      obtain ⟨h₁, hh₁⟩ := hdl_of_join hj
      exact (clash_hdl hgE hpE hh₁ (by rw [congrArg Prod.fst hsh]; exact hhv)).elim
    · intro n hn _ φ e he
      rw [Finset.mem_singleton.1 hn] at he
      exact absurd he (by simp [Cfg.setThr, Cfg.withTbl, Tbl.thDel])
    · intro n hn φ e he
      rw [Finset.mem_singleton.1 hn] at he
      exact absurd he (by simp [Cfg.setThr, Cfg.withTbl, Tbl.thDel])
    · intro s c p₁ hs
      rcases setThr_val hs with ⟨rfl, -, rfl⟩ | ⟨-, hs⟩
      · exact Finset.disjoint_of_subset_left (tkn_subset_of_join hj) (hI.tsOld s _ p ht)
      · exact hI.tsOld s c p₁ hs
  | @newlock R κ p r p' ℓ T' ht htact =>
    cases htact with
    | newlock _ _ _ hprec hnone hpR hj1 hj2 =>
    have hnℓ : ℓ ∉ D := hnB (Finset.mem_singleton_self ℓ)
    have htm := FMap.mem_dom_of_eq_some ht
    have hval : ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p').lk.val ℓ =
        some (R, .free r) := FMap.val_insert_self _ _ _
    refine backInv_of_at (Cl := {ℓ}) (Ct := ∅) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl ?_
      (fun b hb => FMap.val_insert_of_ne _ (Finset.notMem_singleton.1 hb) _) (fun _ _ => rfl) ?_
      (fun a φ h => Or.inl h) hconf ?_ ?_ ?_ ?_ hE hE hE hE ?_
    · intro b hb
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      simp only [Cfg.setThr, Cfg.withTbl, Tbl.lkIns, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert, not_or] at h1 h2
      rcases h1 with (rfl | h) | h
      · exact Finset.mem_singleton_self _
      · exact absurd h h2.1
      · exact absurd h h2.2
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Finset.mem_union_left _ htm
      · exact Finset.mem_union_left _ hb
    · intro n hn R' r' h1 h2
      rw [Finset.mem_singleton.1 hn] at h1
      exact absurd (hxlk (FMap.mem_dom_of_eq_some h1)) hnℓ
    · intro n hn h
      rw [Finset.mem_singleton.1 hn] at h
      exact absurd (hpk2 h) hnℓ
    · intro n hn hnP
      rw [Finset.mem_singleton.1 hn] at hnP
      refine absurd (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, ?_⟩)) hnP
      · exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hval)
      · intro h
        rcases Finset.mem_union.1 h with h | h
        · exact hnℓ (hσlk h)
        · exact hnℓ (hσth h)
    · intro n hn R' e he
      rw [Finset.mem_singleton.1 hn, hval] at he
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact Finset.disjoint_of_subset_left (tkn_subset_of_join hj1) (hI.tsOld t _ p ht)
    · intro s c p₁ hs
      rcases setThr_val hs with ⟨rfl, -, rfl⟩ | ⟨-, hs⟩
      · rw [tkn_join_eq hj2, tkn_cell]
        refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left
          (tkn_subset_of_join (join_comm hj1)) (hI.tsOld s _ p ht), ?_⟩
        exact Finset.disjoint_singleton_left.2 fun h => hnℓ (hDopriv h)
      · exact hI.tsOld s c p₁ hs
  | @fork P Q κ p pc pp pp' z₀ a T' ht hP hpc hj ha hao htact hz haz =>
    cases htact with
    | fork _ _ hna hjh =>
    have hnaD : a ∉ D := hnB (Finset.mem_singleton_self a)
    have htm := FMap.mem_dom_of_eq_some ht
    have hta : t ≠ a := fun h => ha (h ▸ htm)
    have hAa : a ∈ (((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
        (σ.toTbl.thIns a (Q, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Q).lk.dom ∪
        ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
        (σ.toTbl.thIns a (Q, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Q).th.dom) \
        (σ.lk.dom ∪ σ.th.dom) := by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (FMap.mem_dom_of_eq_some
        (FMap.val_insert_self _ _ _)), fun h => ?_⟩
      rcases Finset.mem_union.1 h with h | h
      · exact hnaD (hσlk h)
      · exact hnaD (hσth h)
    refine backInv_of_at (Cl := ∅) (Ct := {a}) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl ?_
      (fun _ _ => rfl) (fun b hb => FMap.val_insert_of_ne _ (Finset.notMem_singleton.1 hb) _) ?_ ?_
      hconf hE hE hE hE ?_ ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, Tbl.thIns, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert, not_or] at h1 h2
      rcases h1 with h | rfl | h
      · exact absurd h h2.1
      · exact Finset.mem_singleton_self _
      · exact absurd h h2.2
    · intro b hb
      simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at hb
      rcases hb with rfl | rfl | hb
      · exact Finset.mem_union_left _ htm
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ hb
    · intro b φ h
      by_cases hb : b = a
      · subst hb
        exact Or.inr hAa
      · exact Or.inl ((FMap.val_insert_of_ne _ hb _).symm.trans h)
    · intro n hn φ p₁ h1 h2
      rw [Finset.mem_singleton.1 hn] at h1
      exact absurd (hxth (FMap.mem_dom_of_eq_some h1)) hnaD
    · intro n hn h
      rw [Finset.mem_singleton.1 hn] at h
      exact absurd (hpk1 h) hnaD
    · intro n hn hnP
      rw [Finset.mem_singleton.1 hn] at hnP
      exact absurd (Finset.mem_union_right _ hAa) hnP
    · intro n hn φ e he
      rw [Finset.mem_singleton.1 hn] at he
      have e1 : ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Q, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Q).th.val a =
          some (Q, .running) := FMap.val_insert_self _ _ _
      rw [e1] at he
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      show Disjoint (tkn (emp : Part 𝔸 W Fml)) _
      rw [tkn_emp]
      exact Finset.disjoint_empty_left _
    · intro s c p₁ hs
      have hs' : (((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Q, .running))).setThr t (κ (Sum.inl a)) pp').pool.val s =
          some (c, p₁) := hs
      rcases setThr_val hs' with ⟨rfl, -, rfl⟩ | ⟨-, hs₂⟩
      · rw [tkn_join_eq hjh, tkn_hdl]
        refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left
          (tkn_subset_of_join (join_comm hj)) (hI.tsOld s _ p ht), ?_⟩
        exact Finset.disjoint_singleton_left.2 fun h => hnaD (hDopriv h)
      · have hs₃ : (σ.setThr a (κ (Sum.inr PUnit.unit)) pc).pool.val s = some (c, p₁) := hs₂
        rcases setThr_val hs₃ with ⟨rfl, -, rfl⟩ | ⟨-, hs₄⟩
        · exact Finset.disjoint_of_subset_left (tkn_subset_of_join hj) (hI.tsOld t _ p ht)
        · exact hI.tsOld s c p₁ hs₄
  | @acquire ℓ κ p r p' T' ht htact =>
    cases htact with
    | acquire _ cl _ hcl hj1 hlkv hj2 hj3 =>
    have htm := FMap.mem_dom_of_eq_some ht
    have hℓ := FMap.mem_dom_of_eq_some hlkv
    have hA0 : (((σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, .held))).setThr t (κ PUnit.unit) p').lk.dom ∪
        ((σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, .held))).setThr t (κ PUnit.unit) p').th.dom) \
        (σ.lk.dom ∪ σ.th.dom) ⊆ ∅ := by
      refine sdiff_empty_of fun b hb => ?_
      simp only [Cfg.setThr, Cfg.withTbl, Tbl.lkIns, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert] at hb ⊢
      rcases hb with (rfl | h) | h
      · exact Or.inl hℓ
      · exact Or.inl h
      · exact Or.inr h
    have hval : ((σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, .held))).setThr t (κ PUnit.unit) p').lk.val ℓ =
        some (cl.fml, .held) := FMap.val_insert_self _ _ _
    refine backInv_of_at (Cl := {ℓ}) (Ct := ∅) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl hA0
      (fun b hb => FMap.val_insert_of_ne _ (Finset.notMem_singleton.1 hb) _) (fun _ _ => rfl) ?_
      (fun a φ h => Or.inl h) hconf ?_ ?_ ?_ ?_ hE hE hE hE ?_
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Finset.mem_union_left _ htm
      · exact Finset.mem_union_left _ hb
    · intro n hn R' r' h1 h2
      rw [Finset.mem_singleton.1 hn] at h1 h2
      have := hI.cpLk ℓ R' r' h1 h2
      rw [hlkv] at this
      exact absurd this (by simp)
    · intro n hn h
      rw [Finset.mem_singleton.1 hn] at h
      obtain ⟨R', hR'⟩ := (hI.deadLk ℓ h).2
      rw [hlkv] at hR'
      exact absurd hR' (by simp)
    · intro n hn hnP R' e he
      rw [Finset.mem_singleton.1 hn] at hnP he
      rw [hval] at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      have hP : ℓ ∉ gh.Pc := fun h => hnP (Finset.mem_union_left _ h)
      refine ⟨?_, fun p₂ hp₂ => disj_empty2 ((hI.tsLkOut ℓ hP cl.fml _ hlkv).2 p₂ hp₂) hA0⟩
      show Disjoint (tkn (emp : Part 𝔸 W Fml)) _
      rw [tkn_emp]
      exact Finset.disjoint_empty_left _
    · intro n hn R' e he
      rw [Finset.mem_singleton.1 hn, hval] at he
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      show Disjoint (tkn (emp : Part 𝔸 W Fml)) _
      rw [tkn_emp]
      exact Finset.disjoint_empty_left _
    · intro s c p₁ hs
      rcases setThr_val hs with ⟨rfl, -, rfl⟩ | ⟨-, hs⟩
      · have hp := hI.tsOld s _ p ht
        rw [tkn_join_eq hj3, tkn_join_eq hj2, tkn_cell]
        refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨
          Finset.disjoint_of_subset_left (tkn_subset_of_join hj1) hp, ?_⟩,
          hI.tsLkOld ℓ cl.fml (.free r) hlkv⟩
        refine Finset.disjoint_of_subset_left ?_ hp
        rw [← tkn_cell (W := W) ℓ cl]
        exact tkn_subset_of_join (join_comm hj1)
      · exact hI.tsOld s c p₁ hs
  | @release ℓ κ p r p' T' ht htact =>
    cases htact with
    | release _ cl _ hheld hj1 hlkv hpR hj2 hj3 =>
    have htm := FMap.mem_dom_of_eq_some ht
    have hℓ := FMap.mem_dom_of_eq_some hlkv
    obtain ⟨e, Ej, hgE, hpE⟩ := fit_env_join hfit ht
    obtain ⟨cp, hcp, hcph⟩ := cell_of_join hj1
    have hA0 : (((σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, .free r))).setThr t (κ PUnit.unit) p').lk.dom ∪
        ((σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, .free r))).setThr t (κ PUnit.unit) p').th.dom) \
        (σ.lk.dom ∪ σ.th.dom) ⊆ ∅ := by
      refine sdiff_empty_of fun b hb => ?_
      simp only [Cfg.setThr, Cfg.withTbl, Tbl.lkIns, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert] at hb ⊢
      rcases hb with (rfl | h) | h
      · exact Or.inl hℓ
      · exact Or.inl h
      · exact Or.inr h
    have hval : ((σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, .free r))).setThr t (κ PUnit.unit) p').lk.val ℓ =
        some (cl.fml, .free r) := FMap.val_insert_self _ _ _
    have hrp : tkn r ⊆ tkn p := (tkn_subset_of_join hj2).trans (tkn_subset_of_join hj1)
    refine backInv_of_at (Cl := {ℓ}) (Ct := ∅) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl hA0
      (fun b hb => FMap.val_insert_of_ne _ (Finset.notMem_singleton.1 hb) _) (fun _ _ => rfl) ?_
      (fun a φ h => Or.inl h) hconf ?_ ?_ ?_ ?_ hE hE hE hE ?_
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Finset.mem_union_left _ htm
      · exact Finset.mem_union_left _ hb
    · intro n hn R' r' h1 h2
      rw [Finset.mem_singleton.1 hn] at h1 h2
      obtain ⟨c, hc, hch⟩ := hI.copy_cell h1 h2
      exact (clash_held hgE hpE hcp (by rw [congrArg (fun r => r.2.1) hsh]; exact hc)
        (hcph hheld) hch).elim
    · intro n hn h
      rw [Finset.mem_singleton.1 hn] at h
      obtain ⟨R', hR'⟩ := hI.park_cell h
      exact (clash_full hgE hpE hcp (by rw [congrArg (fun r => r.2.1) hsh]; exact hR')).elim
    · intro n hn hnP R' e he
      rw [Finset.mem_singleton.1 hn] at hnP he
      rw [hval] at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      have hP : ℓ ∉ gh.Pc := fun h => hnP (Finset.mem_union_left _ h)
      have hold := hI.tsLkOut ℓ hP cl.fml _ hlkv
      refine ⟨disj_empty (Finset.disjoint_union_right.2 ⟨hold.2 r hpR, ?_⟩) hA0,
        fun p₂ hp₂ => disj_empty2 (hold.2 p₂ hp₂) hA0⟩
      exact Finset.disjoint_of_subset_left hrp (hI.tsOld t _ p ht)
    · intro n hn R' e he
      rw [Finset.mem_singleton.1 hn, hval] at he
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact Finset.disjoint_of_subset_left hrp (hI.tsOld t _ p ht)
    · intro s c p₁ hs
      rcases setThr_val hs with ⟨rfl, -, rfl⟩ | ⟨-, hs⟩
      · have hp := hI.tsOld s _ p ht
        rw [tkn_join_eq hj3, tkn_cell]
        refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left
          ((tkn_subset_of_join (join_comm hj2)).trans (tkn_subset_of_join hj1)) hp, ?_⟩
        refine Finset.disjoint_of_subset_left ?_ hp
        rw [← tkn_cell (W := W) ℓ cl]
        exact tkn_subset_of_join (join_comm hj1)
      · exact hI.tsOld s c p₁ hs
  | @destroy ℓ κ p r p' T' ht htact =>
    cases htact with
    | destroy _ R _ hj1 hlkv hj2 =>
    have htm := FMap.mem_dom_of_eq_some ht
    refine backInv_of_at (Cl := {ℓ}) (Ct := ∅) H.tokNamed hI hDσ hDx hBD hDD hBD' rfl ?_
      (fun b hb => FMap.val_erase_of_ne _ (Finset.notMem_singleton.1 hb)) (fun _ _ => rfl) ?_
      (fun a φ h => Or.inl h) hconf ?_ ?_ ?_ ?_ hE hE hE hE ?_
    · refine sdiff_empty_of fun b hb => ?_
      simp only [Cfg.setThr, Cfg.withTbl, Tbl.lkDel, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at hb ⊢
      tauto
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Finset.mem_union_left _ htm
      · exact Finset.mem_union_left _ hb
    · intro n hn R' r' h1 h2
      rw [Finset.mem_singleton.1 hn] at h1 h2
      have := hI.cpLk ℓ R' r' h1 h2
      rw [hlkv] at this
      exact absurd this (by simp)
    · intro n hn h
      rw [Finset.mem_singleton.1 hn] at h
      obtain ⟨R', hR'⟩ := (hI.deadLk ℓ h).2
      rw [hlkv] at hR'
      exact absurd hR' (by simp)
    · intro n hn _ R' e he
      rw [Finset.mem_singleton.1 hn] at he
      exact absurd he (by simp [Cfg.setThr, Cfg.withTbl, Tbl.lkDel])
    · intro n hn R' e he
      rw [Finset.mem_singleton.1 hn] at he
      exact absurd he (by simp [Cfg.setThr, Cfg.withTbl, Tbl.lkDel])
    · intro s c p₁ hs
      rcases setThr_val hs with ⟨rfl, -, rfl⟩ | ⟨-, hs⟩
      · rw [tkn_join_eq hj2]
        exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left (tkn_subset_of_join hj1)
          (hI.tsOld s _ p ht), hI.tsLkOld ℓ R (.free r) hlkv⟩
      · exact hI.tsOld s c p₁ hs

end

end SSA.V292a0645.SC.Pool
