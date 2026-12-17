module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackInvThr.lean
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

omit [Nominal 𝔸 Y] in
private theorem bstep_tbl {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    (h : BStep M sem σ₂ s B N l σ₂') : σ₂'.toTbl = σ₂.toTbl := by
  cases h <;> rfl

omit [Nominal 𝔸 Y] in
private theorem bstep_dom {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    (h : BStep M sem σ₂ s B N l σ₂') (hm : l.made = ∅) : σ₂'.pool.dom ⊆ σ₂.pool.dom := by
  cases h with
  | base hs _ _ _ _ _ _ =>
    simp only [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hs)]
    exact subset_rfl
  | fork _ _ _ _ _ _ _ => exact (Finset.singleton_ne_empty _ hm).elim
  | stop _ _ _ => simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase]; exact Finset.erase_subset _ _
  | stopRest _ _ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase]; exact Finset.erase_subset _ _
  | ret _ => simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase]; exact Finset.erase_subset _ _
  | node hs _ _ =>
    simp only [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hs)]
    exact subset_rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem move_same {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ₁ g₁) (hl : LRel NoRes l l₀) :
    σ₁.pool = σ.pool ∧ σ₁.tok = σ.tok ∧ σ₁.out = σ.out ∧ σ₁.rest = σ.rest := by
  cases h with
  | quiet _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | node _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | cont _ _ _ => exact (LRel.not_cont hl).elim

omit [Nominal 𝔸 Y] in
private theorem bstep_rest {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    (h : BStep M sem σ₂ s B N l σ₂') : ∃ r, Join r σ₂.rest σ₂'.rest := by
  cases h with
  | stopRest _ _ _ hj => exact ⟨_, hj⟩
  | _ => exact ⟨emp, join_comm (join_emp _)⟩

private theorem join_sub_right {a b c d : Part 𝔸 W Fml} (h : Join a b c) (hd : Sub d b)
    : ∃ e, Join a d e := by
  obtain ⟨r, hr⟩ := hd
  obtain ⟨u, hu, -⟩ := join_assoc hr (join_comm h)
  exact ⟨u, join_comm hu⟩

private theorem park_apart {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} (hs : x.pool.pool.val s = some (c, p)) : ∃ e, Join p x.park e := by
  obtain ⟨R, hR, hj⟩ := Cfg.take_thr hI.prodOk hs
  obtain ⟨R', -, hr⟩ := hR.take (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩)
  obtain ⟨r₀, hr₀⟩ := hI.parkRest
  exact join_sub_right hj (Sub.trans ⟨r₀, hr₀⟩ ⟨R', join_comm hr⟩)

private theorem no_two_cells {a b c : Part 𝔸 W Fml} (h : Join a b c) {ℓ : 𝔸} {x : LCell Fml} {hb : Bool}
    {R : Fml} (ha : a.2.2.1.val ℓ = some x) (hb' : b.2.2.1.val ℓ = some (LCell.full hb R)) : False := by
  have h1 := cells_at h ℓ
  rw [ha, hb'] at h1
  obtain ⟨cz, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact LCell.not_cjoin_full hc

private theorem no_two_hdls {a b c : Part 𝔸 W Fml} (h : Join a b c) {n : 𝔸} {x y : Excl Fml}
    (ha : a.2.1.val n = some x) (hb : b.2.1.val n = some y) : False := by
  have h1 := FMap.join_iff.1 (part_join_iff.1 h).2.1 n
  rw [ha, hb] at h1
  obtain ⟨cz, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact Excl.not_cjoin hc

private theorem cell_of_join {a b : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml} (h : Join a (cell W ℓ cl) b) :
    ∃ x, b.2.2.1.val ℓ = some x := by
  obtain ⟨cz, e, -⟩ := cell_sub (Sub.of_join_right h)
  exact ⟨cz, e⟩

omit [Nominal 𝔸 Y] in
private theorem bstep_release {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸} {ℓ : 𝔸} {pR : Part 𝔸 W Fml}
    (h : BStep M sem σ₂ s B N (.node (.release ℓ pR)) σ₂') :
    ∃ c p cl p₀ p₁, σ₂.pool.val s = some (c, p) ∧ cl.held = true ∧ Join p₀ (cell W ℓ cl) p ∧
      Join pR p₁ p₀ := by
  cases h with
  | node hs hn hact =>
    cases hn
    cases hact with
    | release _ cl _ hh hj _ _ hj' _ => exact ⟨_, _, cl, _, _, hs, hh, hj, hj'⟩

omit [Nominal 𝔸 Y] in
private theorem bstep_detach {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸} {a : 𝔸}
    (h : BStep M sem σ₂ s B N (.node (.detach a)) σ₂') :
    ∃ c p Q p', σ₂.pool.val s = some (c, p) ∧ Join p' (hdl W a Q) p := by
  cases h with
  | node hs hn hact =>
    cases hn
    cases hact with
    | detach _ Q _ hj _ _ _ => exact ⟨_, _, Q, _, hs, hj⟩

omit [Nominal 𝔸 Y] in
private theorem bstep_stop {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸} {a : 𝔸} {pq : Part 𝔸 W Fml}
    (h : BStep M sem σ₂ s B N (.node (.stop a pq)) σ₂') :
    ∃ c, σ₂.pool.val a = some (c, pq) := by
  cases h with
  | stop hs _ _ => exact ⟨_, hs⟩
  | stopRest hs _ _ _ => exact ⟨_, hs⟩
  | node _ hn _ => cases hn

private theorem out_tbl {gh : BkGh 𝔸} {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml}
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ y gL gE)
    {σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hmv : Move sem σ g l σ₁ g₁) (hl : LRel NoRes l l₀) (hbs : BStep M sem y.pool s B N l₀ σ₂')
    (hmade : l₀.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → y.pool.lk.val ℓ = none) :
    (∀ ℓ, σ₁.lk.val ℓ = σ.lk.val ℓ ∨
      (∃ R r, σ.lk.val ℓ = some (R, .free r) ∧ (σ₁.lk.val ℓ = some (R, .held) ∨ σ₁.lk.val ℓ = none)) ∨
      (∃ R pR, σ.lk.val ℓ = some (R, .held) ∧ σ₁.lk.val ℓ = some (R, .free pR) ∧
        tkn pR ⊆ tkn y.prod ∧ ℓ ∉ y.park.2.2.1.dom ∧ y.pool.lk.val ℓ = none)) ∧
    (∀ a, σ₁.th.val a = σ.th.val a ∨
      (∃ Q pq, σ.th.val a = some (Q, .running) ∧ σ₁.th.val a = some (Q, .stopped pq) ∧
        tkn pq ⊆ tkn y.prod ∧ a ∈ y.pool.pool.dom) ∨
      (σ₁.th.val a = none ∧ ∃ Q e, σ.th.val a = some (Q, e) ∧
        ((∃ pq, e = .stopped pq) ∨ a ∉ y.park.2.1.dom))) := by
  cases hl with
  | cont _ _ _ hx => exact hx.elim
  | quiet =>
    cases hmv
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  | node l' =>
    cases hmv with
    | node hea _ =>
    cases hea with
    | fork a Q _ _ => exact (Finset.singleton_ne_empty _ hmade).elim
    | gone _ _ _ _ _ _ => exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | stop a Q pq _ hrun hta =>
      cases hta with
      | stop _ Q' _ hrun' _ _ =>
      obtain rfl : Q' = Q := by
        rw [hrun] at hrun'
        exact (Prod.mk.inj (Option.some.inj hrun')).1.symm
      refine ⟨fun _ => Or.inl rfl, fun b => ?_⟩
      by_cases hb : b = a
      · subst hb
        obtain ⟨c, hc⟩ := bstep_stop hbs
        obtain ⟨R, -, hj⟩ := Cfg.take_thr hI.prodOk hc
        refine Or.inr (Or.inl ⟨_, pq, hrun, ?_, tkn_subset_of_join hj, FMap.mem_dom_of_eq_some hc⟩)
        show (σ.th.insert b _).val b = _
        simp
      · left
        show (σ.th.insert a _).val b = _
        simp [hb]
    | node hpl hta =>
      cases hta with
      | fork _ _ _ _ => exact absurd hpl id
      | stop _ _ _ _ _ _ => exact absurd hpl id
      | newlock _ _ _ _ _ _ _ _ => exact (Finset.singleton_ne_empty _ hmade).elim
      | join a Q pq _ hth _ =>
        refine ⟨fun _ => Or.inl rfl, fun b => ?_⟩
        by_cases hb : b = a
        · subst hb
          exact Or.inr (Or.inr ⟨by show (σ.th.erase b).val b = _; simp, Q, _, hth,
            Or.inl ⟨pq, rfl⟩⟩)
        · left
          show (σ.th.erase a).val b = _
          simp [hb]
      | detach a Q e _ _ hth _ =>
        refine ⟨fun _ => Or.inl rfl, fun b => ?_⟩
        by_cases hb : b = a
        · subst hb
          refine Or.inr (Or.inr ⟨by show (σ.th.erase b).val b = _; simp, Q, e, hth, Or.inr ?_⟩)
          intro hk
          obtain ⟨c, p, Q', p', hs, hj⟩ := bstep_detach hbs
          obtain ⟨e', he'⟩ := park_apart hI hs
          obtain ⟨y', hy'⟩ := FMap.mem_dom_iff.1 hk
          exact no_two_hdls he' (hdl_sub (Sub.of_join_right hj)) hy'
        · left
          show (σ.th.erase a).val b = _
          simp [hb]
      | acquire ℓ cl r _ _ hlk _ _ =>
        refine ⟨fun m => ?_, fun _ => Or.inl rfl⟩
        by_cases hm : m = ℓ
        · subst hm
          exact Or.inr (Or.inl ⟨_, r, hlk, Or.inl (by show (σ.lk.insert m _).val m = _; simp)⟩)
        · left
          show (σ.lk.insert ℓ _).val m = _
          simp [hm]
      | destroy ℓ R r _ hlk _ =>
        refine ⟨fun m => ?_, fun _ => Or.inl rfl⟩
        by_cases hm : m = ℓ
        · subst hm
          exact Or.inr (Or.inl ⟨R, r, hlk, Or.inr (by show (σ.lk.erase m).val m = _; simp)⟩)
        · left
          show (σ.lk.erase ℓ).val m = _
          simp [hm]
      | release ℓ cl pR _ _ hlk _ _ _ =>
        refine ⟨fun m => ?_, fun _ => Or.inl rfl⟩
        by_cases hm : m = ℓ
        · subst hm
          obtain ⟨c, p, cl', p₀, p₁, hs, hh, hj, hj'⟩ := bstep_release hbs
          obtain ⟨R, -, hjR⟩ := Cfg.take_thr hI.prodOk hs
          refine Or.inr (Or.inr ⟨cl.fml, pR, hlk, by show (σ.lk.insert m _).val m = _; simp,
            (tkn_subset_of_join hj').trans ((tkn_subset_of_join hj).trans (tkn_subset_of_join hjR)),
            fun hk => ?_, hrel m pR rfl⟩)
          obtain ⟨e', he'⟩ := park_apart hI hs
          obtain ⟨R', hR'⟩ := hI.parkLk m hk
          obtain ⟨x, hx⟩ := cell_of_join hj
          exact no_two_cells he' hx hR'
        · left
          show (σ.lk.insert ℓ _).val m = _
          simp [hm]

private theorem tkn_emp : tkn (emp : Part 𝔸 W Fml) = ∅ := by
  simp [tkn, part_emp]

private theorem tok_W1 : NomSepAlg.W1 𝔸 (Tok 𝔸 Fml) :=
  prodAlg_W1 (FMap.w1 (𝔸 := 𝔸) (β := Excl Fml))
    (prodAlg_W1 (FMap.w1 (𝔸 := 𝔸) (β := LCell Fml)) (FMap.w1 (𝔸 := 𝔸) (β := Excl Fml)))

private theorem tok_func {a b c c' : Tok 𝔸 Fml} (h : Join a b c) (h' : Join a b c') : c = c' := join_func h h'

private theorem supp_tok_join {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c.2 = supp a.2 ∪ supp b.2 :=
  tok_W1 _ _ _ (part_join_iff.1 h).2

private theorem supp_snd_subset (p : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) p.2 ⊆ supp p := by
  have h := supp_prod (𝔸 := 𝔸) p.1 p.2
  rw [Prod.mk.eta] at h
  rw [h]
  exact Finset.subset_union_right

private theorem supp_snd_of_emp {p : Part 𝔸 W Fml} (h : p.1 = emp) : supp (𝔸 := 𝔸) p.2 = supp p := by
  have h' := supp_prod (𝔸 := 𝔸) p.1 p.2
  rw [Prod.mk.eta, h, supp_emp, Finset.empty_union] at h'
  exact h'.symm

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem move_supp_tok {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} (hmv : Move sem σ g l σ₁ g₁) (hl : LRel NoRes l l₀)
    (hmade : l₀.made = ∅) : supp (𝔸 := 𝔸) g₁.2 ⊆ supp g.2 ∪ l.names := by
  have sub : ∀ {a b c : Part 𝔸 W Fml}, Join a b c → supp (𝔸 := 𝔸) a.2 ⊆ supp c.2 := fun h => by
    rw [supp_tok_join h]; exact Finset.subset_union_left
  cases hl with
  | cont _ _ _ hx => exact hx.elim
  | quiet =>
    cases hmv with
    | quiet h => rw [h]; exact Finset.subset_union_left
  | node l' =>
    cases hmv with
    | node hea _ =>
    cases hea with
    | fork a Q _ _ => exact (Finset.singleton_ne_empty _ hmade).elim
    | gone _ _ _ hj _ _ => exact (sub hj).trans Finset.subset_union_left
    | stop a Q pq hj _ hta =>
      cases hta with
      | stop _ _ _ _ _ hj' =>
        exact ((sub (join_comm hj')).trans (sub hj)).trans Finset.subset_union_left
    | node hpl hta =>
      cases hta with
      | fork _ _ _ _ => exact absurd hpl id
      | stop _ _ _ _ _ _ => exact absurd hpl id
      | newlock _ _ _ _ _ _ _ _ => exact (Finset.singleton_ne_empty _ hmade).elim
      | join a Q pq hj _ hj' =>
        rw [supp_tok_join hj']
        refine Finset.union_subset ((sub hj).trans Finset.subset_union_left) ?_
        exact (supp_snd_subset pq).trans ((Finset.subset_union_right).trans Finset.subset_union_right)
      | detach a Q e hj _ _ _ => exact (sub hj).trans Finset.subset_union_left
      | acquire ℓ cl r _ hj _ hj₁ hj' =>
        rw [supp_tok_join hj', supp_tok_join hj₁]
        have h1 := supp_tok_join hj
        rw [supp_snd_of_emp (p := cell W ℓ cl) rfl, supp_cell] at h1
        rw [supp_snd_of_emp (p := cell W ℓ (cl.setHeld true)) rfl, supp_cell]
        intro n hn
        simp only [Finset.mem_union, Finset.mem_insert, LCell.setHeld_fml] at hn ⊢
        have h2 : ∀ m, m ∈ supp (𝔸 := 𝔸) cl.fml → m ∈ supp (𝔸 := 𝔸) g.2 := fun m hm => by
          rw [h1]; simp [hm]
        have h3 : ∀ m, m ∈ supp (𝔸 := 𝔸) _ → m ∈ supp (𝔸 := 𝔸) g.2 := fun m hm => by
          rw [h1]; exact Finset.mem_union_left _ hm
        rcases hn with (hn | rfl | hn) | hn
        · exact Or.inl (h3 _ hn)
        · exact Or.inr (by simp [MvLbl.names, Lbl.names])
        · exact Or.inl (h2 _ hn)
        · exact Or.inr (by simp [MvLbl.names, Lbl.names, supp_snd_subset r hn])
      | release ℓ cl pR _ hj _ _ hj₁ hj' =>
        rw [supp_tok_join hj']
        have h1 := supp_tok_join hj
        have h0 := supp_tok_join hj₁
        rw [supp_snd_of_emp (p := cell W ℓ cl) rfl, supp_cell] at h1
        rw [supp_snd_of_emp (p := cell W ℓ (cl.setHeld false)) rfl, supp_cell]
        intro n hn
        simp only [Finset.mem_union, Finset.mem_insert, LCell.setHeld_fml] at hn
        rcases hn with hn | rfl | hn
        · refine Finset.mem_union_left _ ?_
          rw [h1]
          exact Finset.mem_union_left _ (by rw [h0]; exact Finset.mem_union_right _ hn)
        · exact Finset.mem_union_right _ (by simp [MvLbl.names, Lbl.names])
        · refine Finset.mem_union_left _ ?_
          rw [h1]
          simp [hn]
      | destroy ℓ R r hj _ hj' =>
        rw [supp_tok_join hj']
        refine Finset.union_subset ((sub hj).trans Finset.subset_union_left) ?_
        exact (supp_snd_subset r).trans ((Finset.subset_union_right).trans Finset.subset_union_right)

private theorem out_base (H : BackHyp M sem E fz own G) {σ₂ : Cfg 𝔸 S W Fml Y} {gL P P' : Part 𝔸 W Fml}
    {s : 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {g₀ w : W} {B : Finset 𝔸} {b : S.Ret k} {w' h' : W}
    (hP : BigJoin (σ₂.part gL) σ₂.slots P) (hs : σ₂.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hnf : M.step ⟨k, v⟩ p.1 ≠ none) (hjw : Join p.1 g₀ w) (hact : M.ActStep ⟨k, v⟩ w B b w')
    (hjw' : Join h' g₀ w') (hdv : Disjoint B (supp v))
    (hP' : BigJoin ((σ₂.setThr s (κ b) (h', p.2)).part gL) (σ₂.setThr s (κ b) (h', p.2)).slots P')
    (hB : Disjoint B (supp P.1)) :
    P'.2 = P.2 ∧ own P'.1 ⊆ own P.1 ∪ B := by
  obtain ⟨R, h1, h2⟩ := side_setThr hP hs hP'
  have e2 : P'.2 = P.2 := tok_func (part_join_iff.1 h2).2 (part_join_iff.1 h1).2
  refine ⟨e2, ?_⟩
  have hW := H.w1
  obtain ⟨O, hO, hmem, hsub, hdw⟩ := hact
  have hjR : Join p.1 R.1 P.1 := (part_join_iff.1 h1).1
  have hda : Disjoint B (supp (⟨k, v⟩ : S.Act)) := by rw [ActSig.supp_act]; exact hdv
  have hdR : Disjoint B (supp R.1) :=
    hB.mono_right (by rw [hW _ _ _ hjR]; exact Finset.subset_union_right)
  obtain ⟨w₂', O₂, hj₂', hst₂, hmem₂⟩ :=
    (H.loc ⟨k, v⟩).move hnf hjw hO hmem hsub hda hdw hjw' hjR hdR
  have hjP' : Join h' R.1 P'.1 := (part_join_iff.1 h2).1
  obtain rfl := join_func hj₂' hjP'
  refine H.ownAct ⟨k, v⟩ P.1 B b _ ⟨O₂, hst₂, hmem₂, ?_, hB⟩
  intro n hn
  have h3 := hsub hn
  rw [supp_prod, hW _ _ _ hjw'] at h3
  rw [supp_prod, hW _ _ _ hj₂']
  have hng : n ∉ supp g₀ := fun h =>
    Finset.disjoint_left.1 hdw hn (by rw [hW _ _ _ hjw]; exact Finset.mem_union_right _ h)
  simp only [Finset.mem_union] at h3 ⊢
  tauto

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem out_stop_prod {σ₂ : Cfg 𝔸 S W Fml Y} {gL P P' : Part 𝔸 W Fml} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part gL) σ₂.slots P) (hs : σ₂.pool.val s = some (c, p))
    (htok : σ₂.tok.val s = some Q)
    (hP' : BigJoin (((σ₂.dropThr s).dropTok s).part gL) ((σ₂.dropThr s).dropTok s).slots P') :
    ∃ r, Join P' r P ∧ Join p (runTok W s Q) r := by
  obtain ⟨R, hR, hj⟩ := Cfg.take_thr hP hs
  obtain ⟨R', hR', hj'⟩ := hR.take (Finset.mem_erase.2 ⟨by simp,
    Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htok)⟩)
  rw [Cfg.part_tok_of htok] at hj'
  have e : R' = P' := by
    refine hR'.func ?_
    rw [Cfg.slots_dropTok, Cfg.slots_dropThr, Cfg.part_dropTok, Cfg.part_dropThr] at hP'
    refine hP'.congr fun i hi => ?_
    have h1 := Finset.ne_of_mem_erase hi
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  subst e
  obtain ⟨u, hu, hu'⟩ := join_assoc (join_comm hj') (join_comm hj)
  exact ⟨u, hu', join_comm hu⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem out_stopRest_prod {σ₂ : Cfg 𝔸 S W Fml Y} {gL P P' : Part 𝔸 W Fml} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {p r' : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part gL) σ₂.slots P) (hs : σ₂.pool.val s = some (c, p))
    (htok : σ₂.tok.val s = some Q) (hjr : Join p σ₂.rest r')
    (hP' : BigJoin ((((σ₂.dropThr s).setRest r').dropTok s).part gL)
      (((σ₂.dropThr s).setRest r').dropTok s).slots P') :
    Join P' (runTok W s Q) P := by
  have hsm : Slot.thr s ∈ σ₂.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs)
  have htm : Slot.tok s ∈ σ₂.slots := Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htok)
  rw [Cfg.slots_dropTok, Cfg.slots_setRest, Cfg.slots_dropThr, Cfg.part_dropTok, Cfg.part_setRest,
    Cfg.part_dropThr] at hP'
  have hrm : Slot.rest ∈ (σ₂.slots.erase (.thr s)).erase (.tok s) := by simp
  obtain ⟨R₂, hR₂, hj₂⟩ := hP'.take hrm
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne,
    Function.update_self] at hj₂
  -- the product over the slots but the run token, with the part of the thread and the rest
  obtain ⟨X, hX, hX'⟩ := join_assoc hjr hj₂
  have hR₂' : BigJoin (σ₂.part gL) (((σ₂.slots.erase (.thr s)).erase (.tok s)).erase .rest) R₂ :=
    hR₂.congr fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)),
        Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase hi)))]
  have hb1 : BigJoin (σ₂.part gL) (insert .rest
      (((σ₂.slots.erase (.thr s)).erase (.tok s)).erase .rest)) X :=
    BigJoin.insert (Finset.notMem_erase _ _) hR₂' hX
  have hb2 : BigJoin (σ₂.part gL) (insert (.thr s) (insert .rest
      (((σ₂.slots.erase (.thr s)).erase (.tok s)).erase .rest))) P' := by
    refine BigJoin.insert (by simp) hb1 ?_
    rw [Cfg.part_thr_of hs]
    exact hX'
  have e : insert (Slot.thr s) (insert .rest
      (((σ₂.slots.erase (.thr s)).erase (.tok s)).erase .rest)) = σ₂.slots.erase (.tok s) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2, h3, h4⟩)
      · exact ⟨by simp, hsm⟩
      · exact ⟨by simp, Cfg.rest_mem_slots⟩
      · exact ⟨h2, h4⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : i = .thr s
      · exact Or.inl h3
      by_cases h4 : i = .rest
      · exact Or.inr (Or.inl h4)
      exact Or.inr (Or.inr ⟨h4, h1, h3, h2⟩)
  rw [e] at hb2
  obtain ⟨R, hR, hj⟩ := hP.take htm
  rw [Cfg.part_tok_of htok] at hj
  obtain rfl := hR.func hb2
  exact join_comm hj

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem out_ret_prod {σ₂ : Cfg 𝔸 S W Fml Y} {gL P P' : Part 𝔸 W Fml} {s : 𝔸} {x : Y}
    {p : Part 𝔸 W Fml}
    (hP : BigJoin (σ₂.part gL) σ₂.slots P) (hs : σ₂.pool.val s = some (Tree.ret x, p))
    (hP' : BigJoin (((σ₂.dropThr s).putOut s x p).part gL) ((σ₂.dropThr s).putOut s x p).slots P') :
    ∃ r, Join P' r P := by
  have hsm : Slot.thr s ∈ σ₂.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs)
  rw [Cfg.slots_putOut, Cfg.slots_dropThr, Cfg.part_putOut, Cfg.part_dropThr] at hP'
  obtain ⟨R₂, hR₂, hj₂⟩ := hP'.take (Finset.mem_insert_self _ _)
  simp only [Function.update_self] at hj₂
  have hR₂' : BigJoin (σ₂.part gL) ((σ₂.slots.erase (.thr s)).erase (.out s)) R₂ := by
    rw [Finset.erase_insert_eq_erase] at hR₂
    refine hR₂.congr fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))]
  have hb : BigJoin (σ₂.part gL) (insert (.thr s) ((σ₂.slots.erase (.thr s)).erase (.out s))) P' := by
    refine BigJoin.insert (by simp) hR₂' ?_
    rw [Cfg.part_thr_of hs]
    exact hj₂
  have hsub : insert (Slot.thr s) ((σ₂.slots.erase (.thr s)).erase (.out s)) ⊆ σ₂.slots := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hsm
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  obtain ⟨a, b, ha, hb', hab⟩ := BigJoin.split Finset.disjoint_sdiff
    (by rw [Finset.union_sdiff_of_subset hsub]; exact hP)
  obtain rfl := ha.func hb
  exact ⟨b, hab⟩

private def OutProd (own : W → Finset 𝔸) (gh : BkGh 𝔸) (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (Bn lab : Finset 𝔸) (P' : Part 𝔸 W Fml) : Prop :=
  (∃ r₀ : Part 𝔸 W Fml, tkn P' ⊆ tkn y.prod ∪ tkn r₀ ∧ tkn r₀ ⊆ lab ∧
    Disjoint (tkn r₀) (gh.Pc ∪ y.env.priv)) ∧
  own P'.1 ⊆ own y.prod.1 ∪ Bn ∪ lab ∧
  ∀ ℓ R r, y.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ y.priv →
    ∃ cl, P'.2.2.1.val ℓ = some cl ∧ cl.held = false

private theorem peel {a x b R P : Part 𝔸 W Fml} (h1 : Join a x b) (h2 : Join b R P) :
    ∃ Y, Join a R Y ∧ Join Y x P := by
  obtain ⟨t, ht, ht'⟩ := join_assoc (join_comm h1) h2
  exact ⟨t, ht, join_comm ht'⟩

private theorem cell_eq_of_none {a x b : Part 𝔸 W Fml} (h : Join a x b) {n : 𝔸}
    (hn : x.2.2.1.val n = none) : b.2.2.1.val n = a.2.2.1.val n := by
  have h1 := cells_at h n
  rw [hn] at h1
  exact OJoin.none_right_iff.1 h1

private theorem gain_cell {cy cr cg c' : Option (LCell Fml)} {c₀ : LCell Fml} (hy : cy = some c₀)
    (h0 : c₀.held = false) (hj : OJoin cr cy c') (hz : ∃ w, OJoin cg cr w)
    (hg : cg = some (c₀.setHeld true)) : ∃ cl, c' = some cl ∧ cl.held = false := by
  subst hy hg
  cases cr with
  | none => exact ⟨c₀, hj, h0⟩
  | some x =>
    obtain ⟨w, hw⟩ := hz
    obtain ⟨w', hc, -⟩ := OJoin.some_some_iff.1 hw
    obtain ⟨-, -, -, h4, -⟩ := LCell.cjoin_iff.1 hc
    have hx : x.held = false := by
      cases hxh : x.held
      · rfl
      · exact (h4 ⟨rfl, hxh⟩).elim
    obtain ⟨c, hc', rfl⟩ := OJoin.some_some_iff.1 hj
    obtain ⟨-, -, -, -, h5⟩ := LCell.cjoin_iff.1 hc'
    exact ⟨c, rfl, by rw [h5, hx, h0]; rfl⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
private theorem fit_slot {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} (hf : FitsAt sem σ g z) {i : Slot 𝔸}
    (hi : i ∈ σ.slots) (hie : i ≠ .env) : ∃ e, Join g (σ.part g i) e := by
  obtain ⟨R₁, hR₁, hj⟩ := Cfg.take_env hf.prod
  obtain ⟨R₂, -, hj₂⟩ := hR₁.take (Finset.mem_erase.2 ⟨hie, hi⟩)
  exact join_sub_right hj ⟨R₂, join_comm hj₂⟩

private theorem tkn_join' {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn c = tkn a ∪ tkn b := tk_join h

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem tkn_cell (ℓ : 𝔸) (c : LCell Fml) : tkn (cell W ℓ c) = {ℓ} := by
  simp [tkn, cell]

private theorem tkn_subset_supp (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p :=
  (tk_subset_supp p).trans (supp_snd_subset p)

private theorem supp_fst_subset (p : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) p.1 ⊆ supp p := by
  have h := supp_prod (𝔸 := 𝔸) p.1 p.2
  rw [Prod.mk.eta] at h
  rw [h]
  exact Finset.subset_union_left

private theorem out_node (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ y gL gE) {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Y}
    {p p' P' : Part 𝔸 W Fml} {l' : SSA.Pool.Lbl 𝔸 W Fml} {T₀ T₀' T' : Tbl 𝔸 W Fml}
    (hs : y.pool.pool.val s = some (c, p))
    (hP' : BigJoin ((y.pool.setThr s c' p').part gL) (y.pool.setThr s c' p').slots P')
    (hact : TAct sem T₀ p l' T₀' p') (hea : EAct sem σ.toTbl g l' T' g₁) (hfit : FitsAt sem σ g z)
    (hpl : l'.plain) (hm : l'.made = ∅)
    (hrl : ∀ ℓ r, l' = .release ℓ r → y.pool.lk.val ℓ = none)
    (hgc : ∀ ℓ, ℓ ∈ y.pool.lk.dom → ℓ ∉ y.priv →
      g.2.2.1.val ℓ = (y.prod.2.2.1.val ℓ).map (·.setHeld true))
    (hg₁c : ∀ ℓ, ℓ ∈ y.pool.lk.dom → ℓ ∉ y.priv →
      g₁.2.2.1.val ℓ = (P'.2.2.1.val ℓ).map (·.setHeld true)) :
    OutProd own gh y ∅ l'.names P' := by
  obtain ⟨R, hjP, hjP'⟩ := side_setThr hI.prodOk hs hP'
  have hpP : tkn p ⊆ tkn y.prod := tkn_subset_of_join hjP
  have hRP : tkn R ⊆ tkn y.prod := tkn_subset_of_join (join_comm hjP)
  have hoP : own p.1 ⊆ own y.prod.1 := H.ownSub _ _ _ (part_join_iff.1 hjP).1
  have hoR : own R.1 ⊆ own y.prod.1 := H.ownSub _ _ _ (join_comm (part_join_iff.1 hjP).1)
  have hoP' : own P'.1 ⊆ own p'.1 ∪ own R.1 := H.ownJoin _ _ _ (part_join_iff.1 hjP').1
  have htP' : tkn P' = tkn p' ∪ tkn R := tk_join hjP'
  have hoE : own (emp : W) = ∅ := Finset.subset_empty.1 ((H.ownSupp _).trans (by rw [supp_emp]))
  have hcp : ∀ ℓ R₀ r₀, y.pool.lk.val ℓ = some (R₀, .free r₀) → ℓ ∉ y.priv →
      ∃ c₀, y.prod.2.2.1.val ℓ = some c₀ ∧ c₀.held = false ∧
        g.2.2.1.val ℓ = some (c₀.setHeld true) ∧ σ.lk.val ℓ = some (R₀, .held) := by
    intro ℓ R₀ r₀ h hp
    obtain ⟨c₀, h1, h2⟩ := hI.cpFree ℓ R₀ r₀ h hp
    exact ⟨c₀, h1, h2, by rw [hgc ℓ (FMap.mem_dom_of_eq_some h) hp, h1]; rfl, hI.cpLk ℓ R₀ r₀ h hp⟩
  have hnPc : ∀ n, n ∈ tkn y.prod → n ∉ gh.Pc := fun n hn h =>
    Finset.disjoint_left.1 hI.tsEnv hn (Finset.mem_union_left _ h)
  cases hact with
  | fork _ _ _ _ => exact absurd hpl id
  | stop _ _ _ _ _ _ => exact absurd hpl id
  | newlock _ _ _ _ _ _ _ _ => simp [Lbl.made] at hm
  | join a Q pq hj₀ _ hj₁ =>
    cases hea with
    | node _ hta =>
    cases hta with
    | join _ Q' _ _ hth _ =>
    have ha : a ∈ tkn y.prod := hpP (tkn_subset_of_join (join_comm hj₀) (by simp [tkn, hdl]))
    refine ⟨⟨pq, ?_, (tkn_subset_supp pq).trans Finset.subset_union_right,
      hI.tsThOut a (hnPc a ha) Q' (.stopped pq) hth⟩, ?_, ?_⟩
    · rw [htP', tkn_join' hj₁]
      intro n hn
      simp only [Finset.mem_union] at hn ⊢
      rcases hn with (hn | hn) | hn
      · exact Or.inl (hpP (tkn_subset_of_join hj₀ hn))
      · exact Or.inr hn
      · exact Or.inl (hRP hn)
    · intro n hn
      rcases Finset.mem_union.1 (hoP' hn) with hn | hn
      · rcases Finset.mem_union.1 (H.ownJoin _ _ _ (part_join_iff.1 hj₁).1 hn) with hn | hn
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (hoP (H.ownSub _ _ _ (part_join_iff.1 hj₀).1 hn)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (supp_fst_subset pq (H.ownSupp _ hn)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hoR hn))
    · intro ℓ R₀ r₀ h hp
      obtain ⟨c₀, h1, h2, h3, -⟩ := hcp ℓ R₀ r₀ h hp
      obtain ⟨Y₀, hY, hYP⟩ := peel hj₀ hjP
      obtain ⟨u, hu, hu'⟩ := join_assoc (join_comm hj₁) hjP'
      obtain rfl := join_func hu hY
      have e1 : y.prod.2.2.1.val ℓ = u.2.2.1.val ℓ := cell_eq_of_none hYP rfl
      obtain ⟨e, he⟩ := fit_slot hfit (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hth)) (by simp)
      rw [Cfg.part_ent_of hth] at he
      exact gain_cell (e1.symm.trans h1) h2 (cells_at hu' ℓ) ⟨_, cells_at he ℓ⟩ h3
  | detach a Q e hj _ _ _ =>
    refine ⟨⟨emp, ?_, by rw [tkn_emp]; exact Finset.empty_subset _,
      by rw [tkn_emp]; exact Finset.disjoint_empty_left _⟩, ?_, ?_⟩
    · rw [htP', tkn_emp, Finset.union_empty]
      exact Finset.union_subset ((tkn_subset_of_join hj).trans hpP) hRP
    · intro n hn
      rcases Finset.mem_union.1 (hoP' hn) with hn | hn
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (hoP (H.ownSub _ _ _ (part_join_iff.1 hj).1 hn)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hoR hn))
    · intro ℓ R₀ r₀ h hp
      obtain ⟨c₀, h1, h2⟩ := hI.cpFree ℓ R₀ r₀ h hp
      obtain ⟨Y₀, hY, hYP⟩ := peel hj hjP
      obtain rfl := join_func hY hjP'
      exact ⟨c₀, (cell_eq_of_none hYP rfl).symm.trans h1, h2⟩
  | release ℓ' cl pR hh hj₀ _ _ hj₁ hj₂ =>
    refine ⟨⟨emp, ?_, by rw [tkn_emp]; exact Finset.empty_subset _,
      by rw [tkn_emp]; exact Finset.disjoint_empty_left _⟩, ?_, ?_⟩
    · rw [htP', tkn_emp, Finset.union_empty, tkn_join' hj₂, tkn_cell]
      refine Finset.union_subset (Finset.union_subset
        ((tkn_subset_of_join (join_comm hj₁)).trans ((tkn_subset_of_join hj₀).trans hpP)) ?_) hRP
      refine (Finset.singleton_subset_iff.2 ?_).trans hpP
      exact tkn_subset_of_join (join_comm hj₀) (by rw [tkn_cell]; exact Finset.mem_singleton_self _)
    · intro n hn
      rcases Finset.mem_union.1 (hoP' hn) with hn | hn
      · rcases Finset.mem_union.1 (H.ownJoin _ _ _ (part_join_iff.1 hj₂).1 hn) with hn | hn
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hoP (H.ownSub _ _ _
            (part_join_iff.1 hj₀).1 (H.ownSub _ _ _ (join_comm (part_join_iff.1 hj₁).1) hn))))
        · exact absurd hn (by rw [show (cell W ℓ' (cl.setHeld false)).1 = emp from rfl, hoE]; simp)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hoR hn))
    · cases hea with
      | node _ hta =>
      cases hta with
      | release _ cl₂ _ _ hjg _ _ hjg₁ hjg₂ =>
      intro ℓ R₀ r₀ h hp
      have hne : ℓ ≠ ℓ' := fun e => by rw [e, hrl ℓ' pR rfl] at h; cases h
      obtain ⟨c₀, h1, h2, h3, -⟩ := hcp ℓ R₀ r₀ h hp
      obtain ⟨u, hu, hu'⟩ := join_assoc hj₁ hj₀
      obtain ⟨v, hv, hv'⟩ := join_assoc hu' hjP
      obtain ⟨X, hX, hX'⟩ := join_assoc hj₂ hjP'
      obtain ⟨hf, hf₁, hf₂⟩ := join_assoc' hX' (join_comm hX)
      obtain ⟨t, ht, ht'⟩ := join_assoc hu hv
      obtain ⟨hf', hf₁', hf₂'⟩ := join_assoc' ht' (join_comm ht)
      obtain rfl := join_func hf₁' hf₁
      have e1 : v.2.2.1.val ℓ = P'.2.2.1.val ℓ := by
        rw [cells_at_of_ne hf₂' hne, cells_at_of_ne hf₂ hne]
      have hJ := cells_at (join_comm hv') ℓ
      rw [e1] at hJ
      have hm := cells_at hjg₁ ℓ
      rw [← cells_at_of_ne hjg hne, ← cells_at_of_ne hjg₂ hne] at hm
      exact cell_free_after hJ h1 h2 h3 (hg₁c ℓ (FMap.mem_dom_of_eq_some h) hp) hm
  | acquire ℓ' cl r hh hj₀ _ hj₁ hj₂ =>
    cases hea with
    | node _ hta =>
    cases hta with
    | acquire _ cl₂ _ _ _ hlk _ _ =>
    have hℓ' : ℓ' ∈ tkn y.prod :=
      hpP (tkn_subset_of_join (join_comm hj₀) (by rw [tkn_cell]; exact Finset.mem_singleton_self _))
    refine ⟨⟨r, ?_, (tkn_subset_supp r).trans Finset.subset_union_right,
      (hI.tsLkOut ℓ' (hnPc ℓ' hℓ') _ _ hlk).1⟩, ?_, ?_⟩
    · rw [htP', tkn_join' hj₂, tkn_join' hj₁, tkn_cell]
      intro n hn
      simp only [Finset.mem_union, Finset.mem_singleton] at hn ⊢
      rcases hn with ((hn | rfl) | hn) | hn
      · exact Or.inl (hpP (tkn_subset_of_join hj₀ hn))
      · exact Or.inl hℓ'
      · exact Or.inr hn
      · exact Or.inl (hRP hn)
    · intro n hn
      rcases Finset.mem_union.1 (hoP' hn) with hn | hn
      · rcases Finset.mem_union.1 (H.ownJoin _ _ _ (part_join_iff.1 hj₂).1 hn) with hn | hn
        · rcases Finset.mem_union.1 (H.ownJoin _ _ _ (part_join_iff.1 hj₁).1 hn) with hn | hn
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (hoP (H.ownSub _ _ _ (part_join_iff.1 hj₀).1 hn)))
          · exact absurd hn (by rw [show (cell W ℓ' (cl.setHeld true)).1 = emp from rfl, hoE]; simp)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (supp_fst_subset r (H.ownSupp _ hn)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hoR hn))
    · intro ℓ R₀ r₀ h hp
      obtain ⟨c₀, h1, h2, h3, h4⟩ := hcp ℓ R₀ r₀ h hp
      have hne : ℓ ≠ ℓ' := fun e => by
        rw [e] at h4
        have := hlk.symm.trans h4
        cases this
      obtain ⟨Y₀, hY, hYP⟩ := peel hj₀ hjP
      obtain ⟨W₀, hW₀, hW₀'⟩ := join_assoc (join_comm hj₂) hjP'
      obtain ⟨Y₁, hY₁, hY₁W⟩ := peel hj₁ hW₀
      obtain rfl := join_func hY₁ hY
      have e1 : W₀.2.2.1.val ℓ = some c₀ := by
        rw [cells_at_of_ne hY₁W hne, ← cells_at_of_ne hYP hne, h1]
      obtain ⟨e, he⟩ := fit_slot hfit (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hlk)) (by simp)
      rw [Cfg.part_lock_of hlk] at he
      exact gain_cell e1 h2 (cells_at hW₀' ℓ) ⟨_, cells_at he ℓ⟩ h3
  | destroy ℓ' R' r hj₀ _ hj₁ =>
    cases hea with
    | node _ hta =>
    cases hta with
    | destroy _ R₂ _ _ hlk _ =>
    have hℓ' : ℓ' ∈ tkn y.prod :=
      hpP (tkn_subset_of_join (join_comm hj₀) (by rw [tkn_cell]; exact Finset.mem_singleton_self _))
    refine ⟨⟨r, ?_, (tkn_subset_supp r).trans Finset.subset_union_right,
      (hI.tsLkOut ℓ' (hnPc ℓ' hℓ') _ _ hlk).1⟩, ?_, ?_⟩
    · rw [htP', tkn_join' hj₁]
      intro n hn
      simp only [Finset.mem_union] at hn ⊢
      rcases hn with (hn | hn) | hn
      · exact Or.inl (hpP (tkn_subset_of_join hj₀ hn))
      · exact Or.inr hn
      · exact Or.inl (hRP hn)
    · intro n hn
      rcases Finset.mem_union.1 (hoP' hn) with hn | hn
      · rcases Finset.mem_union.1 (H.ownJoin _ _ _ (part_join_iff.1 hj₁).1 hn) with hn | hn
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (hoP (H.ownSub _ _ _ (part_join_iff.1 hj₀).1 hn)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (supp_fst_subset r (H.ownSupp _ hn)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hoR hn))
    · intro ℓ R₀ r₀ h hp
      obtain ⟨c₀, h1, h2, h3, h4⟩ := hcp ℓ R₀ r₀ h hp
      have hne : ℓ ≠ ℓ' := fun e => by
        rw [e] at h4
        have := hlk.symm.trans h4
        cases this
      obtain ⟨Y₀, hY, hYP⟩ := peel hj₀ hjP
      obtain ⟨u, hu, hu'⟩ := join_assoc (join_comm hj₁) hjP'
      obtain rfl := join_func hu hY
      have e1 : u.2.2.1.val ℓ = some c₀ := by rw [← cells_at_of_ne hYP hne, h1]
      obtain ⟨e, he⟩ := fit_slot hfit (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hlk)) (by simp)
      rw [Cfg.part_lock_of hlk] at he
      exact gain_cell e1 h2 (cells_at hu' ℓ) ⟨_, cells_at he ℓ⟩ h3

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
private theorem OutProd.mono {gh : BkGh 𝔸} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {Bn Bn' lab : Finset 𝔸} {P' : Part 𝔸 W Fml} (h : OutProd own gh y Bn lab P') (hB : Bn ⊆ Bn') :
    OutProd own gh y Bn' lab P' :=
  ⟨h.1, h.2.1.trans (Finset.union_subset_union_left (Finset.union_subset_union_right hB)), h.2.2⟩

private theorem outProd_of_sub (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ y gL gE) {Bn lab : Finset 𝔸} {P' r : Part 𝔸 W Fml}
    (hj : Join P' r y.prod)
    (hex : ∀ ℓ R r₀, y.pool.lk.val ℓ = some (R, .free r₀) → ℓ ∉ y.priv → P'.2.2.1.val ℓ ≠ none) :
    OutProd own gh y Bn lab P' := by
  refine ⟨⟨emp, by rw [tkn_emp, Finset.union_empty]; exact tkn_subset_of_join hj,
    by rw [tkn_emp]; exact Finset.empty_subset _, by rw [tkn_emp]; exact Finset.disjoint_empty_left _⟩,
    (H.ownSub _ _ _ (part_join_iff.1 hj).1).trans
      (Finset.subset_union_left.trans Finset.subset_union_left), ?_⟩
  intro ℓ R r₀ h hp
  obtain ⟨c₀, h1, h2⟩ := hI.cpFree ℓ R r₀ h hp
  have hc := cells_at hj ℓ
  rw [h1] at hc
  cases hP : P'.2.2.1.val ℓ with
  | none => exact absurd hP (hex ℓ R r₀ h hp)
  | some cl =>
    rw [hP] at hc
    exact ⟨cl, rfl, held_false_of_ojoin hc h2⟩

private theorem out_prod (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ y gL gE)
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hbs : BStep M sem y.pool s B N l₀ σ₂') (hmade : l₀.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → y.pool.lk.val ℓ = none)
    (hprod : BigJoin (σ₂'.part gL) σ₂'.slots g₁')
    (hmv : Move sem σ g l σ₁ g₁) (hfit : FitsAt sem σ g z) (hB : Disjoint B (supp y.prod.1))
    (hgc : ∀ ℓ, ℓ ∈ y.pool.lk.dom → ℓ ∉ y.priv →
      g.2.2.1.val ℓ = (y.prod.2.2.1.val ℓ).map (·.setHeld true))
    (hg₁c : ∀ ℓ, ℓ ∈ y.pool.lk.dom → ℓ ∉ y.priv →
      g₁.2.2.1.val ℓ = (g₁'.2.2.1.val ℓ).map (·.setHeld true)) :
    OutProd own gh y B l.names g₁' := by
  -- a free copy: the cell shown before
  have hcp : ∀ ℓ R₀ r₀, y.pool.lk.val ℓ = some (R₀, .free r₀) → ℓ ∉ y.priv →
      ∃ c₀, y.prod.2.2.1.val ℓ = some c₀ ∧ c₀.held = false ∧
        g.2.2.1.val ℓ = some (c₀.setHeld true) := by
    intro ℓ R₀ r₀ h hp
    obtain ⟨c₀, h1, h2⟩ := hI.cpFree ℓ R₀ r₀ h hp
    exact ⟨c₀, h1, h2, by rw [hgc ℓ (FMap.mem_dom_of_eq_some h) hp, h1]; rfl⟩
  -- a cell after, from the cell shown after
  have hex : (∀ ℓ, ℓ ∈ y.pool.lk.dom → ℓ ∉ y.priv → g₁.2.2.1.val ℓ = g.2.2.1.val ℓ) →
      ∀ ℓ R r₀, y.pool.lk.val ℓ = some (R, .free r₀) → ℓ ∉ y.priv → g₁'.2.2.1.val ℓ ≠ none := by
    intro he ℓ R r₀ h hp hn
    obtain ⟨c₀, -, -, h3⟩ := hcp ℓ R r₀ h hp
    have := hg₁c ℓ (FMap.mem_dom_of_eq_some h) hp
    rw [he ℓ (FMap.mem_dom_of_eq_some h) hp, h3, hn] at this
    cases this
  cases hl with
  | cont _ _ _ hx => exact hx.elim
  | quiet =>
    have hq : g₁.2 = g.2 := by cases hmv with | quiet h => exact h
    have he : ∀ ℓ, ℓ ∈ y.pool.lk.dom → ℓ ∉ y.priv → g₁.2.2.1.val ℓ = g.2.2.1.val ℓ :=
      fun ℓ _ _ => by rw [hq]
    cases hbs with
    | base hs hnf hjw hact hjw' hdv _ =>
      obtain ⟨e2, ho⟩ := out_base H hI.prodOk hs hnf hjw hact hjw' hdv hprod hB
      refine ⟨⟨emp, by
          rw [show tkn g₁' = tkn y.prod from tk_eq_of_snd e2, tkn_emp, Finset.union_empty],
        by rw [tkn_emp]; exact Finset.empty_subset _,
        by rw [tkn_emp]; exact Finset.disjoint_empty_left _⟩,
        ho.trans Finset.subset_union_left, fun ℓ R r₀ h hp => ?_⟩
      rw [show g₁'.2.2.1 = y.prod.2.2.1 from congrArg (fun t : Tok 𝔸 Fml => t.2.1) e2]
      exact hI.cpFree ℓ R r₀ h hp
    | ret hs =>
      obtain ⟨r, hr⟩ := out_ret_prod hI.prodOk hs hprod
      exact outProd_of_sub H hI hr (hex he)
  | node l' =>
    cases hbs with
    | fork _ _ _ _ _ _ _ => exact (Finset.singleton_ne_empty _ hmade).elim
    | stop hs htok _ =>
      obtain ⟨u, hu, hu'⟩ := out_stop_prod hI.prodOk hs htok hprod
      refine (outProd_of_sub H hI hu ?_)
      cases hmv with
      | node hea _ =>
      cases hea with
      | gone _ _ _ hj _ _ =>
        exact hex fun ℓ _ _ => (cell_eq_of_none hj rfl).symm
      | node hpl _ => exact absurd hpl id
      | stop a Q pq hj _ hta =>
        cases hta with
        | stop _ _ _ _ _ hj' =>
        intro ℓ R r₀ h hp
        obtain ⟨c₀, h1, h2, h3⟩ := hcp ℓ R r₀ h hp
        have hJ := cells_at hu ℓ
        rw [cell_eq_of_none hu' rfl] at hJ
        have hm := cells_at hj' ℓ
        rw [← cell_eq_of_none hj rfl] at hm
        obtain ⟨cl, hcl, -⟩ :=
          cell_free_after hJ h1 h2 h3 (hg₁c ℓ (FMap.mem_dom_of_eq_some h) hp) hm
        rw [hcl]
        exact Option.some_ne_none _
    | stopRest hs htok _ hjr =>
      have hj := out_stopRest_prod hI.prodOk hs htok hjr hprod
      refine outProd_of_sub H hI hj fun ℓ R r₀ h hp => ?_
      obtain ⟨c₀, h1, -⟩ := hI.cpFree ℓ R r₀ h hp
      rw [← cell_eq_of_none hj rfl, h1]
      exact Option.some_ne_none _
    | node hs hn hact =>
      cases hmv with
      | node hea _ =>
      have hB0 : _ := NodeOf.made_subset hn
      refine (out_node H hI hs hprod hact hea hfit hn.plain ?_ (fun ℓ r e => hrel ℓ r (by rw [e]))
        hgc hg₁c).mono (Finset.empty_subset _)
      exact hmade

theorem proof_backInv_thr_out (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hbs : BStep M sem y.pool s B N l₀ σ₂') (hmade : l₀.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → y.pool.lk.val ℓ = none)
    (_hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀ = .node (.stop a p) → stripTok y.priv p = p)
    (hprod : BigJoin (σ₂'.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)) σ₂'.slots g₁')
    (hhid : Disjoint l.names y.env.free) :
    BackInvRestAt M sem E own G gh D σ g z y B N l σ₁ g₁
      (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound, y.seen ∪ B ∪ l.names, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) := by
  intro hI hDσ hDy hfit hlw hlw' hmv hfit₁ hBD hout hout₁ hg hg₁
  have hT : σ₂'.toTbl = y.pool.toTbl := bstep_tbl hbs
  have hlk : σ₂'.lk = y.pool.lk := congrArg Tbl.lk hT
  have hth : σ₂'.th = y.pool.th := congrArg Tbl.th hT
  have hpd : σ₂'.pool.dom ⊆ y.pool.pool.dom := bstep_dom hbs hmade
  have hsame := move_same hmv hl
  have hsn : y.seen ⊆ y.seen ∪ B ∪ l.names := Finset.subset_union_left.trans Finset.subset_union_left
  have hDD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨hgv, hnm⟩ := hl.names_noRes
  have hpool' : Supports (↑(y.seen ∪ B ∪ l.names) : Set 𝔸) σ₂' :=
    (hbs.supports H.w1 H.pers H.noInv hI.seenPool).1.mono (Finset.coe_subset.2
      (Finset.union_subset_union_right (hgv ▸ MvLbl.given_subset_names l)))
  obtain ⟨hLk, hTh⟩ := out_tbl hI hmv hl hbs hmade hrel
  have hlkd : σ₁.lk.dom ⊆ σ.lk.dom := fun m hm => by
    obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hm
    rcases hLk m with h | ⟨R, r, h, -⟩ | ⟨R, pR, h, -⟩
    · rw [h] at hv
      exact FMap.mem_dom_of_eq_some hv
    · exact FMap.mem_dom_of_eq_some h
    · exact FMap.mem_dom_of_eq_some h
  have hthd : σ₁.th.dom ⊆ σ.th.dom := fun m hm => by
    obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hm
    rcases hTh m with h | ⟨Q, pq, h, -⟩ | ⟨h, -⟩
    · rw [h] at hv
      exact FMap.mem_dom_of_eq_some hv
    · exact FMap.mem_dom_of_eq_some h
    · rw [h] at hv
      cases hv
  have hB : Disjoint B (supp y.prod.1) := hBD.mono_right
    (((supp_fst_subset y.prod).trans (supp_subset (LzSt.supports_iff.1 hDy).2.1)).trans
      Finset.subset_union_left)
  have hgc : ∀ ℓ, ℓ ∈ y.pool.lk.dom → ℓ ∉ y.priv →
      g.2.2.1.val ℓ = (y.prod.2.2.1.val ℓ).map (·.setHeld true) := fun ℓ h1 h2 => by
    rw [show g.2.2.1 = y.shown.2.2.1 from congrArg (fun t : Tok 𝔸 Fml => t.2.1) hg]
    exact LzSt.shown_cell y h1 h2
  have hg₁c : ∀ ℓ, ℓ ∈ y.pool.lk.dom → ℓ ∉ y.priv →
      g₁.2.2.1.val ℓ = (g₁'.2.2.1.val ℓ).map (·.setHeld true) := fun ℓ h1 h2 => by
    rw [show g₁.2.2.1 = _ from congrArg (fun t : Tok 𝔸 Fml => t.2.1) hg₁]
    refine LzSt.shown_cell (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound, y.seen ∪ B ∪ l.names, y.park⟩ :
      LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) ?_ h2
    show ℓ ∈ σ₂'.lk.dom
    rw [hlk]
    exact h1
  have hop := out_prod H hI hl hbs hmade hrel hprod hmv hfit hB hgc hg₁c
  refine {
    prodOk := hprod
    libProd := hI.libProd
    libFix := (let ⟨s₀, h1, h2, h3, h4⟩ := hI.libFix; ⟨s₀, h1, h2, h3.trans hsn, h4⟩)
    libThr := by rw [hsame.1]; exact hI.libThr
    ownWait := by rw [hlk, hth]; exact hI.ownWait
    tkWait := Finset.disjoint_of_subset_left hop.1.choose_spec.1
      (Finset.disjoint_union_left.2 ⟨hI.tkWait, Finset.disjoint_of_subset_left
        hop.1.choose_spec.2.1 hlw⟩)
    privWait := hI.privWait
    seenG := hI.seenG.trans hsn
    seenD := by
      have hDp : Supports (↑D : Set 𝔸) y.pool := (LzSt.supports_iff.1 hDy).1
      have h1 := MvLbl.supports_iff.1 (hbs.supports H.w1 H.pers H.noInv hDp).2
      have h2 : l₀.given ⊆ D := hgv ▸ hmv.given_subset hDσ
      have h3 : B ⊆ N := hbs.made_subset H.w1
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      rcases ha with (ha | ha) | ha
      · exact Or.inl (Or.inl (hI.seenD ha))
      · exact Or.inl (Or.inr (h3 ha))
      · rw [hnm] at ha
        rcases Finset.mem_union.1 (h1 ha) with hb | hb
        · rcases Finset.mem_union.1 hb with hb | hb
          · exact Or.inl (Or.inl hb)
          · exact Or.inl (Or.inr (h3 hb))
        · exact Or.inl (Or.inl (h2 hb))
    seenPool := hpool'
    seenProd := Cfg.supports_prod hpool' ((lib_part_supports hI.seenEnv).mono (Finset.coe_subset.2 hsn)) hprod
    seenEnv := hI.seenEnv.mono (Finset.coe_subset.2 hsn)
    seenWait := hI.seenWait.trans hsn
    seenPriv := hI.seenPriv.trans hsn
    conf := by
      obtain ⟨s₀, hs₀, hd₀⟩ := hI.conf
      exact ⟨s₀ ∪ l.names, hmv.supports (hs₀.mono (Finset.coe_subset.2 Finset.subset_union_left))
        Finset.subset_union_right, Finset.disjoint_union_left.2 ⟨hd₀,
          Finset.disjoint_union_right.2 ⟨hlw, hhid⟩⟩⟩
    libConf := hI.libConf
    noOwn := Finset.disjoint_of_subset_left hop.2.1 (Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hI.noOwn, hBD.mono_right
        (Finset.subset_union_left.trans' (hI.seenWait.trans hI.seenD))⟩, hlw⟩)
    parkHeap := hI.parkHeap
    cpLk := by
      intro ℓ R r h hp
      rw [hlk] at h
      have h0 := hI.cpLk ℓ R r h hp
      rcases hLk ℓ with e1 | ⟨R', r', h1, -⟩ | ⟨R', pR, -, -, -, -, h3⟩
      · rw [e1]
        exact h0
      · rw [h0] at h1
        cases h1
      · rw [h3] at h
        cases h
    cpFree := by
      intro ℓ R r h hp
      rw [hlk] at h
      exact hop.2.2 ℓ R r h hp
    deadLk := by
      intro ℓ hℓ
      obtain ⟨h1, R, h2⟩ := hI.deadLk ℓ hℓ
      refine ⟨by rw [hlk]; exact h1, ?_⟩
      rcases hLk ℓ with e1 | ⟨R', r', h3, -⟩ | ⟨R', pR, -, -, -, h4, -⟩
      · exact ⟨R, by rw [e1]; exact h2⟩
      · rw [h2] at h3
        cases h3
      · exact absurd hℓ h4
    cpTh := by
      intro a ha hp
      rw [hth] at ha
      obtain ⟨h1, h2, Q, p, h3, h4⟩ := hI.cpTh a ha hp
      refine ⟨by rw [hsame.1]; exact h1, fun h => h2 (hpd h), Q, p, by rw [hth]; exact h3, ?_⟩
      rcases hTh a with e1 | ⟨Q', pq, -, -, -, h5⟩ | ⟨h5, -⟩
      · rw [e1]
        exact h4
      · exact absurd h5 h2
      · exact Or.inl h5
    deadTh := by
      intro a ha
      obtain ⟨h1, Q, h2⟩ := hI.deadTh a ha
      refine ⟨by rw [hth]; exact h1, ?_⟩
      rcases hTh a with e1 | ⟨Q', pq, -, -, -, h5⟩ | ⟨-, Q', e, h5, ⟨pq, rfl⟩ | h6⟩
      · exact ⟨Q, by rw [e1]; exact h2⟩
      · exact absurd h5 (hI.deadThr a ha).2
      · rw [h2] at h5
        cases h5
      · exact absurd ha h6
    deadThr := by
      rw [hsame.1]
      exact fun a ha => ⟨(hI.deadThr a ha).1, fun h => (hI.deadThr a ha).2 (hpd h)⟩
    privApart := hI.privApart.mono_right (Finset.union_subset_union hlkd hthd)
    libPrivApart := hI.libPrivApart.mono_right (Finset.union_subset_union hlkd hthd)
    pcFree := hI.pcFree
    pcD := hI.pcD.trans hDD
    pcApart := by rw [hlk, hth]; exact hI.pcApart
    tokOut := by rw [hsame.2.1]; exact hI.tokOut
    tsLkOut := by
      intro ℓ hℓ R e h
      rcases hLk ℓ with e1 | ⟨R', r, h1, h2 | h2⟩ | ⟨R', pR, h1, h2, ht, -, -⟩
      · rw [e1] at h
        exact hI.tsLkOut ℓ hℓ R e h
      · rw [h2] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨?_, (hI.tsLkOut ℓ hℓ _ _ h1).2⟩
        show Disjoint (tkn emp) _
        rw [tkn_emp]
        exact Finset.disjoint_empty_left _
      · rw [h2] at h
        cases h
      · rw [h2] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨hI.tsEnv.mono_left ht, (hI.tsLkOut ℓ hℓ _ _ h1).2⟩
    tsThOut := by
      intro a ha Q e h
      rcases hTh a with e1 | ⟨Q', pq, h1, h2, ht, -⟩ | ⟨h2, -⟩
      · rw [e1] at h
        exact hI.tsThOut a ha Q e h
      · rw [h2] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hI.tsEnv.mono_left ht
      · rw [h2] at h
        cases h
    tsOld := by rw [hsame.1]; exact hI.tsOld
    tsEnv := Finset.disjoint_of_subset_left hop.1.choose_spec.1
      (Finset.disjoint_union_left.2 ⟨hI.tsEnv, hop.1.choose_spec.2.2⟩)
    privThr := by rw [hsame.1]; exact hI.privThr
    parkRest := by
      obtain ⟨r₀, hr₀⟩ := hI.parkRest
      obtain ⟨r, hr⟩ := bstep_rest hbs
      obtain ⟨u, -, hu⟩ := join_assoc (join_comm hr₀) (join_comm hr)
      exact ⟨u, join_comm hu⟩
    parkLk := hI.parkLk
    parkPriv := hI.parkPriv
    bdWait := hI.bdWait
    tsLkOld := by
      intro ℓ R e h
      rcases hLk ℓ with e1 | ⟨R', r, h1, h2 | h2⟩ | ⟨R', pR, h1, h2, ht, -, -⟩
      · rw [e1] at h
        exact hI.tsLkOld ℓ R e h
      · rw [h2] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        show Disjoint (tkn emp) _
        rw [tkn_emp]
        exact Finset.disjoint_empty_left _
      · rw [h2] at h
        cases h
      · rw [h2] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact (hI.tsEnv.mono_left ht).mono_right Finset.subset_union_right
    tsThOld := by
      intro a Q e h
      rcases hTh a with e1 | ⟨Q', pq, h1, h2, ht, -⟩ | ⟨h2, -⟩
      · rw [e1] at h
        exact hI.tsThOld a Q e h
      · rw [h2] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact (hI.tsEnv.mono_left ht).mono_right Finset.subset_union_right
      · rw [h2] at h
        cases h
    shWait := by
      show Disjoint (supp (𝔸 := 𝔸) (LzSt.shown (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound,
        y.seen ∪ B ∪ l.names, y.park⟩ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2) y.wait
      rw [← hg₁]
      refine Finset.disjoint_of_subset_left (move_supp_tok hmv hl hmade) ?_
      exact Finset.disjoint_union_left.2 ⟨by rw [hg]; exact hI.shWait, hlw⟩
    cpRun := by rw [hth]; exact hI.cpRun
    deadRun := hI.deadRun
    tkFree := Finset.disjoint_of_subset_left hop.1.choose_spec.1
      (Finset.disjoint_union_left.2 ⟨hI.tkFree, Finset.disjoint_of_subset_left
        hop.1.choose_spec.2.1 hhid⟩)
    gFree := hI.gFree
    restThr := by rw [hsame.1]; exact Finset.disjoint_of_subset_left hpd hI.restThr
    libTok := by rw [hsame.2.1]; exact hI.libTok
    libPrivThr := by rw [hsame.1]; exact hI.libPrivThr
    libOld := hI.libOld }

private theorem own_bj_emp {f : Slot 𝔸 → Part 𝔸 W Fml} :
    ∀ t : Finset (Slot 𝔸), (∀ k ∈ t, f k = emp) → BigJoin f t emp := by
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => BigJoin.empty
  | insert i t hi ih =>
    intro h
    refine BigJoin.insert hi (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) ?_
    rw [h i (Finset.mem_insert_self i t)]
    exact join_emp _

private theorem own_prodK {f f' : Slot 𝔸 → Part 𝔸 W Fml} {s s' K : Finset (Slot 𝔸)} {x x' : Part 𝔸 W Fml}
    (hx : BigJoin f s x) (hx' : BigJoin f' s' x') (hs : s \ K = s' \ K)
    (hf : ∀ k ∈ s \ K, f k = f' k) (he : ∀ k ∈ K, k ∉ s → f k = emp)
    (he' : ∀ k ∈ K, k ∉ s' → f' k = emp) :
    ∃ F a a', BigJoin f K a ∧ BigJoin f' K a' ∧ Join a F x ∧ Join a' F x' := by
  have key : ∀ (g : Slot 𝔸 → Part 𝔸 W Fml) (t : Finset (Slot 𝔸)) (y : Part 𝔸 W Fml),
      BigJoin g t y → (∀ k ∈ K, k ∉ t → g k = emp) →
      ∃ a F, BigJoin g K a ∧ BigJoin g (t \ K) F ∧ Join a F y := by
    intro g t y hy hg
    have h1 : BigJoin g (t ∪ (K \ t)) y :=
      BigJoin.union Finset.disjoint_sdiff hy
        (own_bj_emp _ fun k hk => hg k (Finset.mem_sdiff.1 hk).1 (Finset.mem_sdiff.1 hk).2)
        (join_emp y)
    have e : t ∪ (K \ t) = K ∪ (t \ K) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [e] at h1
    exact BigJoin.split Finset.disjoint_sdiff h1
  obtain ⟨a, F, ha, hF, hj⟩ := key f s x hx he
  obtain ⟨a', F', ha', hF', hj'⟩ := key f' s' x' hx' he'
  have hF'' : BigJoin f' (s' \ K) F := by
    rw [← hs]
    exact hF.congr hf
  obtain rfl := hF''.func hF'
  exact ⟨F, a, a', ha, ha', hj, hj'⟩

private theorem own_bj_two {f : Slot 𝔸 → Part 𝔸 W Fml} {i j : Slot 𝔸} {a : Part 𝔸 W Fml} (hij : i ≠ j)
    (h : BigJoin f {i, j} a) : Join (f i) (f j) a := by
  obtain ⟨r, hr, hj⟩ := h.take (Finset.mem_insert_self i {j})
  rw [Finset.erase_insert (by simpa using hij), BigJoin.singleton_iff] at hr
  rw [hr] at hj
  exact hj

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_part_emp {σ : Cfg 𝔸 S W Fml Y} {g : Part 𝔸 W Fml} {k : Slot 𝔸} (hk : k ∉ σ.slots) :
    σ.part g k = emp := by
  cases k with
  | thr t => simp [Cfg.part, FMap.not_mem_dom_iff.1 (fun h => hk (Cfg.thr_mem_slots.2 h))]
  | tok t => exact Cfg.part_tok_none (FMap.not_mem_dom_iff.1 (fun h => hk (Cfg.tok_mem_slots.2 h)))
  | lock ℓ => simp [Cfg.part, FMap.not_mem_dom_iff.1 (fun h => hk (Cfg.lock_mem_slots.2 h))]
  | ent a => simp [Cfg.part, FMap.not_mem_dom_iff.1 (fun h => hk (Cfg.ent_mem_slots.2 h))]
  | out t => simp [Cfg.part, FMap.not_mem_dom_iff.1 (fun h => hk (Cfg.out_mem_slots.2 h))]
  | rest => exact absurd Cfg.rest_mem_slots hk
  | env => exact absurd Cfg.env_mem_slots hk

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_node_prod {σ : Cfg 𝔸 S W Fml Y} {g za zb : Part 𝔸 W Fml} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} {j : Slot 𝔸}
    (hza : BigJoin (σ.part g) σ.slots za)
    (hzb : BigJoin (((σ.withTbl T').setThr t c' p').part g) ((σ.withTbl T').setThr t c' p').slots zb)
    (ht : σ.pool.val t = some (c, p)) (hj : j ≠ .thr t)
    (hpart : ∀ k, k ≠ j → (σ.withTbl T').part g k = σ.part g k)
    (hslots : ∀ k, k ≠ j → (k ∈ (σ.withTbl T').slots ↔ k ∈ σ.slots)) :
    ∃ F a a', Join p (σ.part g j) a ∧ Join p' ((σ.withTbl T').part g j) a' ∧ Join a F za ∧
      Join a' F zb := by
  have htm : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨F, a, a', ha, ha', hjF, hjF'⟩ := own_prodK (K := {Slot.thr t, j}) hza hzb
    (by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hk, h1, h2⟩
        refine ⟨?_, h1, h2⟩
        rw [Cfg.slots_setThr]
        exact Finset.mem_insert_of_mem ((hslots k h2).2 hk)
      · rintro ⟨hk, h1, h2⟩
        refine ⟨?_, h1, h2⟩
        rw [Cfg.slots_setThr] at hk
        exact (hslots k h2).1 ((Finset.mem_insert.1 hk).resolve_left h1))
    (by
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Cfg.part_setThr, Function.update_of_ne hk.2.1, hpart k hk.2.2])
    (fun k _ hk => own_part_emp hk) (fun k _ hk => own_part_emp hk)
  have h1 := own_bj_two hj.symm ha
  have h2 := own_bj_two hj.symm ha'
  rw [Cfg.part_thr_of ht] at h1
  rw [Cfg.part_setThr, Function.update_self, Function.update_of_ne hj] at h2
  exact ⟨F, a, a', h1, h2, hjF, hjF'⟩

private theorem own_rearr {p₀ d p e a p' : Part 𝔸 W Fml} (h1 : Join p₀ d p) (h2 : Join p e a)
    (h3 : Join p₀ e p') : Join p' d a := by
  obtain ⟨de, hde, hp₀⟩ := join_assoc h1 h2
  obtain ⟨hf, h4, h5⟩ := join_assoc' hp₀ (join_comm hde)
  obtain rfl := join_func h4 h3
  exact h5

private theorem own_base {p₀ d a F za d' a' zb : Part 𝔸 W Fml} (h1 : Join p₀ d a) (h2 : Join a F za)
    (h3 : Join p₀ d' a') (h4 : Join a' F zb) : ∃ X, Join X d za ∧ Join X d' zb := by
  obtain ⟨X, hX, hdX⟩ := join_assoc (join_comm h1) h2
  obtain ⟨X', hX', hdX'⟩ := join_assoc (join_comm h3) h4
  rw [join_func hX' hX] at hdX'
  exact ⟨X, join_comm hdX, join_comm hdX'⟩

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

variable {σ : Cfg 𝔸 S W Fml Y} {g za zb : Part 𝔸 W Fml} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_slots_thDel {a : 𝔸} (k : Slot 𝔸) (hk : k ≠ .ent a) :
    k ∈ (σ.withTbl (σ.toTbl.thDel a)).slots ↔ k ∈ σ.slots := by
  rw [Cfg.slots_thDel, Finset.mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_slots_lkIns {ℓ : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)} (k : Slot 𝔸) (hk : k ≠ .lock ℓ) :
    k ∈ (σ.withTbl (σ.toTbl.lkIns ℓ e)).slots ↔ k ∈ σ.slots := by
  rw [Cfg.slots_lkIns, Finset.mem_insert]
  exact ⟨fun h => h.resolve_left hk, Or.inr⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_slots_lkDel {ℓ : 𝔸} (k : Slot 𝔸) (hk : k ≠ .lock ℓ) :
    k ∈ (σ.withTbl (σ.toTbl.lkDel ℓ)).slots ↔ k ∈ σ.slots := by
  rw [Cfg.slots_lkDel, Finset.mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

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

variable {σ : Cfg 𝔸 S W Fml Y} {g za zb : Part 𝔸 W Fml} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}

variable (hza : BigJoin (σ.part g) σ.slots za)
  (hzb : BigJoin (((σ.withTbl T').setThr t c' p').part g) ((σ.withTbl T').setThr t c' p').slots zb)
  (ht : σ.pool.val t = some (c, p))

include hza hzb ht

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_join {a : 𝔸} {pq : Part 𝔸 W Fml} (hT : TAct sem σ.toTbl p (.join a pq) T' p') :
    T' = σ.toTbl.thDel a ∧ ∃ Q, σ.th.val a = some (Q, .stopped pq) ∧ Sub (hdl W a Q) p ∧
      ∃ X, Join X (hdl W a Q) za ∧ Join X emp zb := by
  cases hT with
  | join _ Q _ hj hth hj' =>
    obtain ⟨F, x, x', h1, h2, h3, h4⟩ := own_node_prod (j := .ent a) hza hzb ht (by simp)
      (fun k hk => by rw [Cfg.part_thDel, Function.update_of_ne hk]) (fun k hk => own_slots_thDel k hk)
    rw [Cfg.part_ent_of hth] at h1
    rw [Cfg.part_thDel, Function.update_self] at h2
    exact ⟨rfl, Q, hth, ⟨_, hj⟩, own_base (own_rearr hj h1 hj') h3 h2 h4⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_detach {a : 𝔸} (hT : TAct sem σ.toTbl p (.detach a) T' p') :
    T' = σ.toTbl.thDel a ∧ ∃ Q e, σ.th.val a = some (Q, e) ∧ Sub (hdl W a Q) p ∧
      ∃ X, Join X (hdl W a Q) za ∧ Join X emp zb := by
  cases hT with
  | detach _ Q e hj _ hth he =>
    obtain ⟨F, x, x', h1, h2, h3, h4⟩ := own_node_prod (j := .ent a) hza hzb ht (by simp)
      (fun k hk => by rw [Cfg.part_thDel, Function.update_of_ne hk]) (fun k hk => own_slots_thDel k hk)
    rw [Cfg.part_ent_of hth, he] at h1
    rw [Cfg.part_thDel, Function.update_self] at h2
    obtain rfl := join_func h1 (join_emp p)
    exact ⟨rfl, Q, e, hth, ⟨_, hj⟩, own_base hj h3 h2 h4⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_destroy {ℓ : 𝔸} {r : Part 𝔸 W Fml} (hT : TAct sem σ.toTbl p (.destroy ℓ r) T' p') :
    T' = σ.toTbl.lkDel ℓ ∧ ∃ R, σ.lk.val ℓ = some (R, .free r) ∧
      ∃ X, Join X (cell W ℓ (LCell.full false R)) za ∧ Join X emp zb := by
  cases hT with
  | destroy _ R _ hj hlk hj' =>
    obtain ⟨F, x, x', h1, h2, h3, h4⟩ := own_node_prod (j := .lock ℓ) hza hzb ht (by simp)
      (fun k hk => by rw [Cfg.part_lkDel, Function.update_of_ne hk]) (fun k hk => own_slots_lkDel k hk)
    rw [Cfg.part_lock_of hlk] at h1
    rw [Cfg.part_lkDel, Function.update_self] at h2
    exact ⟨rfl, R, hlk, own_base (own_rearr hj h1 hj') h3 h2 h4⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_acquire {ℓ : 𝔸} {r : Part 𝔸 W Fml} (hT : TAct sem σ.toTbl p (.acquire ℓ r) T' p') :
    ∃ cl, Sub (cell W ℓ cl) p ∧ σ.lk.val ℓ = some (cl.fml, .free r) ∧
      T' = σ.toTbl.lkIns ℓ (cl.fml, .held) ∧
      ∃ X, Join X (cell W ℓ cl) za ∧ Join X (cell W ℓ (cl.setHeld true)) zb := by
  cases hT with
  | acquire _ cl _ _ hj hlk hj₁ hj' =>
    obtain ⟨F, x, x', h1, h2, h3, h4⟩ := own_node_prod (j := .lock ℓ) hza hzb ht (by simp)
      (fun k hk => by rw [Cfg.part_lkIns, Function.update_of_ne hk]) (fun k hk => own_slots_lkIns k hk)
    rw [Cfg.part_lock_of hlk] at h1
    rw [Cfg.part_lkIns, Function.update_self] at h2
    obtain rfl := join_func h2 (join_emp p')
    obtain ⟨u, hu, hcu⟩ := join_assoc (join_comm hj) h1
    exact ⟨cl, ⟨_, hj⟩, hlk, rfl, own_base (join_comm hcu) h3 (own_rearr hj₁ hj' hu) h4⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_release {ℓ : 𝔸} {r : Part 𝔸 W Fml} (hT : TAct sem σ.toTbl p (.release ℓ r) T' p') :
    ∃ cl, cl.held = true ∧ Sub (cell W ℓ cl) p ∧ σ.lk.val ℓ = some (cl.fml, .held) ∧
      T' = σ.toTbl.lkIns ℓ (cl.fml, .free r) ∧
      ∃ X, Join X (cell W ℓ cl) za ∧ Join X (cell W ℓ (cl.setHeld false)) zb := by
  cases hT with
  | release _ cl _ hh hj hlk _ hj₁ hj' =>
    obtain ⟨F, x, x', h1, h2, h3, h4⟩ := own_node_prod (j := .lock ℓ) hza hzb ht (by simp)
      (fun k hk => by rw [Cfg.part_lkIns, Function.update_of_ne hk]) (fun k hk => own_slots_lkIns k hk)
    rw [Cfg.part_lock_of hlk] at h1
    rw [Cfg.part_lkIns, Function.update_self] at h2
    obtain rfl := join_func h1 (join_emp p)
    exact ⟨cl, hh, ⟨_, hj⟩, hlk, rfl, own_base hj h3 (own_rearr hj' h2 (join_comm hj₁)) h4⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_newlock {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (hT : TAct sem σ.toTbl p (.newlock ℓ R r) T' p') :
    σ.lk.val ℓ = none ∧ T' = σ.toTbl.lkIns ℓ (R, .free r) ∧
      ∃ X, Join X emp za ∧ Join X (cell W ℓ (LCell.full false R)) zb := by
  cases hT with
  | newlock _ _ _ _ hlk _ hj hj' =>
    obtain ⟨F, x, x', h1, h2, h3, h4⟩ := own_node_prod (j := .lock ℓ) hza hzb ht (by simp)
      (fun k hk => by rw [Cfg.part_lkIns, Function.update_of_ne hk]) (fun k hk => own_slots_lkIns k hk)
    rw [show σ.part g (.lock ℓ) = emp by simp [Cfg.part, hlk]] at h1
    rw [Cfg.part_lkIns, Function.update_self] at h2
    obtain rfl := join_func h1 (join_emp p)
    exact ⟨hlk, rfl, own_base (join_emp _) h3 (own_rearr hj' h2 (join_comm hj)) h4⟩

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

private theorem own_bj_three {f : Slot 𝔸 → Part 𝔸 W Fml} {i j k : Slot 𝔸} {a : Part 𝔸 W Fml} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (h : BigJoin f {i, j, k} a) :
    ∃ u, Join (f j) (f k) u ∧ Join (f i) u a := by
  obtain ⟨r, hr, hj⟩ := h.take (Finset.mem_insert_self i {j, k})
  rw [Finset.erase_insert (by simp [hij, hik])] at hr
  exact ⟨r, own_bj_two hjk hr, hj⟩

private theorem own_emp_left {a b : Part 𝔸 W Fml} (h : Join emp a b) : b = a :=
  join_func h (join_comm (join_emp a))

private theorem own_emp_right {a b : Part 𝔸 W Fml} (h : Join a emp b) : b = a :=
  join_func h (join_emp a)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_stop {σ : Cfg 𝔸 S W Fml Y} {g za zb : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} {Q : Fml}
    (hza : BigJoin (σ.part g) σ.slots za)
    (hzb : BigJoin ((((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).part g)
      (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).slots zb)
    (ht : σ.pool.val t = some (c, p)) (htok : σ.tok.val t = some Q)
    (hth : σ.th.val t = some (Q, .running)) : Join zb (runTok W t Q) za := by
  obtain ⟨F, a, a', ha, ha', hjF, hjF'⟩ := own_prodK (K := {Slot.thr t, Slot.tok t, Slot.ent t}) hza hzb
    (by
      ext k
      simp only [Cfg.slots_dropTok, Cfg.slots_dropThr, Cfg.slots_thIns, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      tauto)
    (by
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Cfg.part_dropTok, Cfg.part_dropThr, Cfg.part_thIns]
      simp [hk.2.1, hk.2.2.1, hk.2.2.2])
    (fun k _ hk => own_part_emp hk) (fun k _ hk => own_part_emp hk)
  obtain ⟨u, hu, hau⟩ := own_bj_three (by simp) (by simp) (by simp) ha
  obtain ⟨u', hu', hau'⟩ := own_bj_three (by simp) (by simp) (by simp) ha'
  rw [Cfg.part_thr_of ht] at hau
  rw [Cfg.part_tok_of htok, Cfg.part_ent_of hth] at hu
  rw [Cfg.part_dropTok, Cfg.part_dropThr, Cfg.part_thIns] at hau' hu'
  simp at hau' hu'
  rw [own_emp_right hu] at hau
  rw [own_emp_left hu'] at hau'
  rw [own_emp_left hau'] at hjF'
  obtain ⟨X, h1, h2⟩ := own_base hau hjF (join_emp p) hjF'
  obtain rfl := own_emp_right h2
  exact h1

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_stopRest {σ : Cfg 𝔸 S W Fml Y} {g za zb : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {p r' : Part 𝔸 W Fml} {Q : Fml}
    (hza : BigJoin (σ.part g) σ.slots za)
    (hzb : BigJoin ((((σ.dropThr t).setRest r').dropTok t).part g)
      (((σ.dropThr t).setRest r').dropTok t).slots zb)
    (ht : σ.pool.val t = some (c, p)) (htok : σ.tok.val t = some Q) (hj : Join p σ.rest r') :
    Join zb (runTok W t Q) za := by
  obtain ⟨F, a, a', ha, ha', hjF, hjF'⟩ := own_prodK (K := {Slot.thr t, Slot.tok t, Slot.rest}) hza hzb
    (by
      ext k
      simp only [Cfg.slots_dropTok, Cfg.slots_dropThr, Cfg.slots_setRest, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      tauto)
    (by
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Cfg.part_dropTok, Cfg.part_setRest, Cfg.part_dropThr]
      simp [hk.2.1, hk.2.2.1, hk.2.2.2])
    (fun k _ hk => own_part_emp hk) (fun k _ hk => own_part_emp hk)
  obtain ⟨u, hu, hau⟩ := own_bj_three (by simp) (by simp) (by simp) ha
  obtain ⟨u', hu', hau'⟩ := own_bj_three (by simp) (by simp) (by simp) ha'
  rw [Cfg.part_thr_of ht] at hau
  rw [Cfg.part_tok_of htok] at hu
  rw [Cfg.part_dropTok, Cfg.part_setRest, Cfg.part_dropThr] at hau' hu'
  simp at hau' hu'
  rw [own_emp_left hu'] at hau'
  rw [own_emp_left hau'] at hjF'
  have hu2 : Join σ.rest (runTok W t Q) u := join_comm hu
  obtain ⟨w, hw1, hw2⟩ := join_assoc' hau hu2
  rw [join_func hw1 hj] at hw2
  obtain ⟨X, h1, h2⟩ := own_base hw2 hjF (join_emp _) hjF'
  obtain rfl := own_emp_right h2
  exact h1

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_ret {σ : Cfg 𝔸 S W Fml Y} {g za zb : Part 𝔸 W Fml} {t : 𝔸} {x : Y}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hza : BigJoin (σ.part g) σ.slots za)
    (hzb : BigJoin (((σ.dropThr t).putOut t x p).part g) ((σ.dropThr t).putOut t x p).slots zb)
    (ht : σ.pool.val t = some (c, p)) : ∃ o, Join zb o za := by
  obtain ⟨F, a, a', ha, ha', hjF, hjF'⟩ := own_prodK (K := {Slot.thr t, Slot.out t}) hza hzb
    (by
      ext k
      simp only [Cfg.slots_putOut, Cfg.slots_dropThr, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      tauto)
    (by
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Cfg.part_putOut, Cfg.part_dropThr]
      simp [hk.2.1, hk.2.2])
    (fun k _ hk => own_part_emp hk) (fun k _ hk => own_part_emp hk)
  have hau := own_bj_two (by simp) ha
  have hau' := own_bj_two (by simp) ha'
  rw [Cfg.part_thr_of ht] at hau
  rw [Cfg.part_putOut, Cfg.part_dropThr] at hau'
  simp at hau'
  rw [own_emp_left hau'] at hjF'
  obtain ⟨X, h1, h2⟩ := own_base hau hjF (join_emp p) hjF'
  obtain rfl := own_emp_right h2
  exact ⟨_, h1⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_prod_fork {σ : Cfg 𝔸 S W Fml Y} {g za zb : Part 𝔸 W Fml} {t a : 𝔸}
    {c c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R Y} {p pc pp pp' : Part 𝔸 W Fml} {Q : Fml}
    (hza : BigJoin (σ.part g) σ.slots za)
    (hzb : BigJoin (((((σ.setThr a c₁ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t c₂
      pp').setTok a Q).part g)
      (((((σ.setThr a c₁ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t c₂ pp').setTok a
        Q).slots) zb)
    (ht : σ.pool.val t = some (c, p)) (hj : Join pc pp p) (ha : a ∉ σ.pool.dom)
    (hth : σ.th.val a = none) (htk : σ.tok.val a = none) (hjh : Join pp (hdl W a Q) pp') :
    ∃ e, Join za e zb ∧ e.1 = emp ∧ tkn e ⊆ {a} ∧ ∀ ℓ, e.2.2.1.val ℓ = none := by
  have hta : t ≠ a := fun h => ha (h ▸ FMap.mem_dom_of_eq_some ht)
  have e0 : (σ.setThr a c₁ pc).withTbl (σ.toTbl.thIns a (Q, .running)) =
      (σ.setThr a c₁ pc).withTbl ((σ.setThr a c₁ pc).toTbl.thIns a (Q, .running)) := rfl
  rw [e0] at hzb
  obtain ⟨F, x, x', hx, hx', hjF, hjF'⟩ :=
    own_prodK (K := {Slot.thr t, Slot.thr a, Slot.tok a, Slot.ent a}) hza hzb
    (by
      ext k
      simp only [Cfg.slots_setTok, Cfg.slots_setThr, Cfg.slots_thIns, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      tauto)
    (by
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Cfg.part_setTok, Cfg.part_setThr, Cfg.part_thIns, Cfg.part_setThr]
      simp [hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2])
    (fun k _ hk => own_part_emp hk) (fun k _ hk => own_part_emp hk)
  obtain ⟨r, hr, hxr⟩ := hx.take (Finset.mem_insert_self _ _)
  obtain ⟨r', hr', hxr'⟩ := hx'.take (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert (by simp [hta])] at hr hr'
  obtain ⟨u, hu, hru⟩ := own_bj_three (by simp) (by simp) (by simp) hr
  obtain ⟨u', hu', hru'⟩ := own_bj_three (by simp) (by simp) (by simp) hr'
  have e1 : σ.part g (.thr a) = emp := own_part_emp (by simpa using ha)
  have e2 : σ.part g (.tok a) = emp := own_part_emp (by simpa using FMap.not_mem_dom_iff.2 htk)
  have e3 : σ.part g (.ent a) = emp := own_part_emp (by simpa using FMap.not_mem_dom_iff.2 hth)
  simp only [e1, e2, e3] at hu hru
  rw [Cfg.part_thr_of ht] at hxr
  rw [Cfg.part_setTok, Cfg.part_setThr, Cfg.part_thIns, Cfg.part_setThr] at hu' hru' hxr'
  simp [Ne.symm hta] at hu' hru' hxr'
  rw [own_emp_right hu] at hru
  rw [own_emp_right hru] at hxr
  rw [own_emp_right hu'] at hru'
  rw [own_emp_right hxr] at hjF
  obtain ⟨hw, h1, h2⟩ := join_assoc hjh hxr'
  obtain ⟨hp, h3, h4⟩ := join_assoc' h1 hru'
  obtain ⟨e, he, h5⟩ := join_assoc (join_comm h3) h4
  obtain ⟨ppc, h6, h7⟩ := join_assoc' h2 h5
  rw [join_func h6 (join_comm hj)] at h7
  obtain ⟨X, hX1, hX2⟩ := own_base (join_emp p) hjF h7 hjF'
  rw [← own_emp_right hX1] at hX2
  refine ⟨e, hX2, join_func (part_join_iff.1 he).1 (join_emp _), ?_, fun ℓ => ?_⟩
  · show tk e ⊆ _
    rw [tk_join he]
    intro n hn
    simp [tk, hdl, runTok] at hn
    simp [hn]
  · have := cells_at he ℓ
    exact OJoin.none_left_iff.1 this

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_setRest {σ : Cfg 𝔸 S W Fml Y} {g r' k₀ G : Part 𝔸 W Fml} (hj : Join σ.rest k₀ r')
    (h : BigJoin ((σ.setRest r').part g) (σ.setRest r').slots G) :
    ∃ zb, BigJoin (σ.part g) σ.slots zb ∧ Join zb k₀ G := by
  rw [Cfg.slots_setRest] at h
  obtain ⟨R, hR, hjR⟩ := h.take Cfg.rest_mem_slots
  rw [Cfg.part_setRest, Function.update_self] at hjR
  have hR' : BigJoin (σ.part g) (σ.slots.erase .rest) R :=
    hR.congr fun i hi => by rw [Cfg.part_setRest, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  obtain ⟨bc, hbc, hk⟩ := join_assoc (join_comm hj) hjR
  exact ⟨bc, BigJoin.of_take Cfg.rest_mem_slots hR' hbc, join_comm hk⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_thr_sub {σ : Cfg 𝔸 S W Fml Y} {g P : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} (hP : BigJoin (σ.part g) σ.slots P)
    (ht : σ.pool.val t = some (c, p)) : Sub p P := by
  obtain ⟨r, -, hj⟩ := hP.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  exact ⟨r, join_comm hj⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_tok_sub {σ : Cfg 𝔸 S W Fml Y} {g P : Part 𝔸 W Fml} {t : 𝔸} {Q : Fml}
    (hP : BigJoin (σ.part g) σ.slots P) (ht : σ.tok.val t = some Q) : Sub (runTok W t Q) P := by
  obtain ⟨r, -, hj⟩ := hP.take (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_tok_of ht] at hj
  exact ⟨r, join_comm hj⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_withTbl_prod {σ₂ : Cfg 𝔸 S W Fml Y} {P₀ : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ g P : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀) (hP : BigJoin (σ₂.part g) σ₂.slots P) :
    BigJoin ((σ₂.withTbl T₁).part g) (σ₂.withTbl T₁).slots P := by
  cases hkind with
  | deferRel hl _ _ =>
    rw [Cfg.slots_lkIns, Cfg.part_lkIns]
    refine BigJoin.insert (fun h => by simp [FMap.not_mem_dom_iff.2 hl] at h) (hP.congr fun i hi => ?_) ?_
    · rw [Function.update_of_ne]
      rintro rfl
      simp [FMap.not_mem_dom_iff.2 hl] at hi
    · rw [Function.update_self]
      exact join_comm (join_emp P)
  | deferStop hth _ _ _ =>
    rw [Cfg.slots_thIns, Cfg.part_thIns]
    refine BigJoin.insert (fun h => by simp [FMap.not_mem_dom_iff.2 hth] at h)
      (hP.congr fun i hi => ?_) ?_
    · rw [Function.update_of_ne]
      rintro rfl
      simp [FMap.not_mem_dom_iff.2 hth] at hi
    · rw [Function.update_self]
      exact join_comm (join_emp P)
  | _ => exact hP

private structure OwnSum (σ₂ : Cfg 𝔸 S W Fml Y) (P₀ : Finset 𝔸) (s : 𝔸) (B : Finset 𝔸) (σ₂' : Cfg 𝔸 S W Fml Y)
    (k₀ P g₁' p X A A'' : Part 𝔸 W Fml) : Prop where
  thr : ∃ c, σ₂.pool.val s = some (c, p)
  dom : σ₂'.pool.dom ⊆ σ₂.pool.dom ∪ B
  rest : ∃ q, Join q σ₂.rest σ₂'.rest
  jA : Join X A P
  jA' : Join X A'' g₁'
  emp' : A''.1 = emp
  tkn' : tkn A'' ⊆ tkn P ∪ B
  lk : ∀ ℓ, (σ₂'.lk.val ℓ = σ₂.lk.val ℓ ∧ A''.2.2.1.val ℓ = none) ∨ (ℓ ∈ B ∧ σ₂.lk.val ℓ = none) ∨
    σ₂'.lk.val ℓ = none ∨ ∃ cl : LCell Fml, Sub (cell W ℓ cl) p ∧
      ((cl.held = true ∧ (∃ r, σ₂'.lk.val ℓ = some (cl.fml, .free r)) ∧ A = cell W ℓ cl ∧
        A'' = cell W ℓ (cl.setHeld false)) ∨ σ₂'.lk.val ℓ = some (cl.fml, .held))
  th : ∀ a, σ₂'.th.val a = σ₂.th.val a ∨ a ∈ B ∨ σ₂'.th.val a = none ∨
    (a = s ∧ s ∉ σ₂'.pool.dom ∧ ∃ Q pq, σ₂'.th.val s = some (Q, .stopped pq) ∧
      (σ₂.th.val s = some (Q, .running) ∨
        (σ₂.th.val s = none ∧ s ∉ P₀ ∧ k₀ = runTok W s Q ∧ σ₂.tok.val s = some Q)))
  k0 : k₀ = emp ∨ (∃ Q, k₀ = runTok W s Q ∧ σ₂.tok.val s = some Q ∧ s ∉ P₀ ∧ B = ∅) ∨
    (∃ ℓ R r, k₀ = cell W ℓ (LCell.full true R) ∧ σ₂.lk.val ℓ = some (R, .free r) ∧ ℓ ∉ P₀ ∧
      σ₂'.lk.val ℓ = none ∧ B = ∅) ∨
    (∃ a Q e, k₀ = hdl W a Q ∧ σ₂.th.val a = some (Q, e) ∧ a ∉ P₀ ∧ σ₂'.th.val a = none ∧
      Sub (hdl W a Q) p ∧ B = ∅)

private theorem own_run_dom {r P : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml} (h : Join r (runTok W a Q) P) :
    a ∈ P.2.2.2.dom := by
  obtain ⟨-, -, -, h3⟩ := part_join_iff.1 h
  rw [FMap.join_dom h3]
  simp [runTok]

private theorem own_tkn_sub {a P : Part 𝔸 W Fml} (h : Sub a P) : tkn a ⊆ tkn P := by
  obtain ⟨r, hr⟩ := h
  exact tkn_subset_of_join (join_comm hr)

private theorem own_sub_trans {a b c : Part 𝔸 W Fml} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨r', hr'⟩ := h2
  obtain ⟨u, -, hu⟩ := join_assoc (join_comm hr) (join_comm hr')
  exact ⟨u, join_comm hu⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_clash {σ₂ : Cfg 𝔸 S W Fml Y} {s : 𝔸} {a a' : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml}
    (h1 : σ₂.pool.val s = some (Tree.node a κ, p)) (h2 : σ₂.pool.val s = some (Tree.node a' κ', p')) :
    a.kind = a'.kind :=
  congrArg ActSig.Act.kind (Tree.node_act_inj (congrArg Prod.fst (Option.some.inj (h1.symm.trans h2))))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_kind_plain {σ₂ : Cfg 𝔸 S W Fml Y} {P₀ : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀) {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hp : σ₂.pool.val s = some (Tree.node a κ, p))
    (h1 : a.kind ≠ .inr .release) (h2 : a.kind ≠ .inr .stop) (h3 : a.kind ≠ .inr .destroy)
    (h4 : a.kind ≠ .inr .join) (h5 : a.kind ≠ .inr .detach) : T₁ = σ₂.toTbl ∧ k₀ = emp := by
  cases hkind with
  | plain => exact ⟨rfl, rfl⟩
  | deferRel _ _ h => exact absurd (own_clash hp h) h1
  | deferStop _ _ h _ => exact absurd (own_clash hp h) h2
  | destroy _ _ h => exact absurd (own_clash hp h) h3
  | join _ _ h => exact absurd (own_clash hp h) h4
  | detach _ _ h => exact absurd (own_clash hp h) h5

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_kind_ret {σ₂ : Cfg 𝔸 S W Fml Y} {P₀ : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀) {x : Y} {p : Part 𝔸 W Fml}
    (hp : σ₂.pool.val s = some (Tree.ret x, p)) : T₁ = σ₂.toTbl ∧ k₀ = emp := by
  have bad : ∀ {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, σ₂.pool.val s = some (Tree.node a κ, p') → False := fun h =>
    Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj (hp.symm.trans h)))
  cases hkind with
  | plain => exact ⟨rfl, rfl⟩
  | deferRel _ _ h => exact (bad h).elim
  | deferStop _ _ h _ => exact (bad h).elim
  | destroy _ _ h => exact (bad h).elim
  | join _ _ h => exact (bad h).elim
  | detach _ _ h => exact (bad h).elim

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_act {σ₂ : Cfg 𝔸 S W Fml Y} {s : 𝔸} {a a' : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml}
    (h1 : σ₂.pool.val s = some (Tree.node a κ, p)) (h2 : σ₂.pool.val s = some (Tree.node a' κ', p')) :
    a = a' ∧ p = p' := by
  have h := Option.some.inj (h1.symm.trans h2)
  exact ⟨Tree.node_act_inj (congrArg Prod.fst h), congrArg Prod.snd h⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_kind_rel {σ₂ : Cfg 𝔸 S W Fml Y} {P₀ : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀) {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hp : σ₂.pool.val s = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p)) :
    (T₁ = σ₂.toTbl ∧ k₀ = emp) ∨
      ∃ R, T₁ = σ₂.toTbl.lkIns ℓ (R, .held) ∧ k₀ = emp ∧ σ₂.lk.val ℓ = none ∧ ℓ ∉ P₀ := by
  cases hkind with
  | plain => exact Or.inl ⟨rfl, rfl⟩
  | deferRel hl hP h =>
    obtain ⟨e, -⟩ := own_act hp h
    cases e
    exact Or.inr ⟨_, rfl, rfl, hl, hP⟩
  | deferStop _ _ h _ => cases own_clash hp h
  | destroy _ _ h => cases own_clash hp h
  | join _ _ h => cases own_clash hp h
  | detach _ _ h => cases own_clash hp h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_kind_stop {σ₂ : Cfg 𝔸 S W Fml Y} {P₀ : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀)
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hp : σ₂.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    (T₁ = σ₂.toTbl ∧ k₀ = emp) ∨
      ∃ Q, T₁ = σ₂.toTbl.thIns s (Q, .running) ∧ k₀ = runTok W s Q ∧ σ₂.th.val s = none ∧ s ∉ P₀ ∧
        σ₂.tok.val s = some Q := by
  cases hkind with
  | plain => exact Or.inl ⟨rfl, rfl⟩
  | deferRel _ _ h => cases own_clash hp h
  | deferStop hth hP _ htk => exact Or.inr ⟨_, rfl, rfl, hth, hP, htk⟩
  | destroy _ _ h => cases own_clash hp h
  | join _ _ h => cases own_clash hp h
  | detach _ _ h => cases own_clash hp h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_kind_destroy {σ₂ : Cfg 𝔸 S W Fml Y} {P₀ : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀) {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hp : σ₂.pool.val s = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p)) :
    T₁ = σ₂.toTbl ∧ (k₀ = emp ∨
      ∃ R r, k₀ = cell W ℓ (LCell.full true R) ∧ σ₂.lk.val ℓ = some (R, .free r) ∧ ℓ ∉ P₀) := by
  cases hkind with
  | plain => exact ⟨rfl, Or.inl rfl⟩
  | deferRel _ _ h => cases own_clash hp h
  | deferStop _ _ h _ => cases own_clash hp h
  | destroy hl hP h =>
    obtain ⟨e, -⟩ := own_act hp h
    cases e
    exact ⟨rfl, Or.inr ⟨_, _, rfl, hl, hP⟩⟩
  | join _ _ h => cases own_clash hp h
  | detach _ _ h => cases own_clash hp h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_kind_join {σ₂ : Cfg 𝔸 S W Fml Y} {P₀ : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀) {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hp : σ₂.pool.val s = some (Tree.node ⟨.inr .join, a⟩ κ, p)) :
    T₁ = σ₂.toTbl ∧ (k₀ = emp ∨
      ∃ Q pq, k₀ = hdl W a Q ∧ σ₂.th.val a = some (Q, .stopped pq) ∧ a ∉ P₀) := by
  cases hkind with
  | plain => exact ⟨rfl, Or.inl rfl⟩
  | deferRel _ _ h => cases own_clash hp h
  | deferStop _ _ h _ => cases own_clash hp h
  | destroy _ _ h => cases own_clash hp h
  | join hth hP h =>
    obtain ⟨e, -⟩ := own_act hp h
    cases e
    exact ⟨rfl, Or.inr ⟨_, _, rfl, hth, hP⟩⟩
  | detach _ _ h => cases own_clash hp h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_kind_detach {σ₂ : Cfg 𝔸 S W Fml Y} {P₀ : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀) {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hp : σ₂.pool.val s = some (Tree.node ⟨.inr .detach, a⟩ κ, p)) :
    T₁ = σ₂.toTbl ∧ (k₀ = emp ∨
      ∃ Q e, k₀ = hdl W a Q ∧ σ₂.th.val a = some (Q, e) ∧ a ∉ P₀) := by
  cases hkind with
  | plain => exact ⟨rfl, Or.inl rfl⟩
  | deferRel _ _ h => cases own_clash hp h
  | deferStop _ _ h _ => cases own_clash hp h
  | destroy _ _ h => cases own_clash hp h
  | join _ _ h => cases own_clash hp h
  | detach hth hP h =>
    obtain ⟨e, -⟩ := own_act hp h
    cases e
    exact ⟨rfl, Or.inr ⟨_, _, rfl, hth, hP⟩⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_dom_setThr {σ : Cfg 𝔸 S W Fml Y} {T' : Tbl 𝔸 W Fml} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml} {B : Finset 𝔸}
    (ht : σ.pool.val t = some (c, p)) : ((σ.withTbl T').setThr t c' p').pool.dom ⊆ σ.pool.dom ∪ B := by
  intro n hn
  simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at hn
  rcases hn with rfl | hn
  · exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some ht)
  · exact Finset.mem_union_left _ hn

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
private theorem own_sum {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {P₀ B N : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ r' g P g₁' : Part 𝔸 W Fml} (hkind : OwnKind σ₂ P₀ s T₁ k₀)
    (hst : Step M sem (σ₂.withTbl T₁) g s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      σ₂.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hprod : BigJoin ((σ₂'.setRest r').part g) (σ₂'.setRest r').slots g₁')
    (hP : BigJoin (σ₂.part g) σ₂.slots P) :
    ∃ p X A A'', OwnSum σ₂ P₀ s B σ₂' k₀ P g₁' p X A A'' := by
  obtain ⟨zb, hzb, hzk⟩ := own_setRest hj hprod
  have hza := own_withTbl_prod hkind hP
  have hre : ∃ q, Join q σ₂.rest σ₂.rest := ⟨emp, join_comm (join_emp _)⟩
  have hsub : ∀ {a b : Part 𝔸 W Fml}, Join a b P → tkn b ⊆ tkn P ∪ B := fun h =>
    (tkn_subset_of_join (join_comm h)).trans Finset.subset_union_left
  have he0 : tkn (emp : Part 𝔸 W Fml) ⊆ tkn P ∪ B := by rw [tkn_emp]; exact Finset.empty_subset _
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | @fork _ _ _ _ _ _ _ _ a _ ht _ _ hjp ha _ hT hz hz' =>
    obtain ⟨rfl, rfl⟩ := own_kind_plain hkind ht (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    obtain rfl := own_emp_right hzk
    cases hT with
    | fork _ Q hth hjh =>
    rw [hz.func hza] at hz'
    have htk : σ₂.tok.val a = none := by
      cases h : σ₂.tok.val a with
      | none => rfl
      | some Q' => exact absurd (let ⟨_, hr⟩ := own_tok_sub hP h; own_run_dom hr) hz'
    obtain ⟨e, he, he1, he2, he3⟩ := own_prod_fork hza hzb ht hjp ha hth htk hjh
    refine ⟨_, P, emp, e, ⟨⟨_, ht⟩, ?_, hre, join_emp _, he, he1, he2.trans Finset.subset_union_right,
      fun ℓ => Or.inl ⟨rfl, he3 ℓ⟩, fun b => ?_, Or.inl rfl⟩⟩
    · intro n hn
      simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at hn
      rcases hn with rfl | rfl | hn
      · exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some ht)
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ hn
    · by_cases hb : b = a
      · exact Or.inr (Or.inl (Finset.mem_singleton.2 hb))
      · exact Or.inl (FMap.val_insert_of_ne _ hb _)
  | stop ht htok hth _ =>
    rcases own_kind_stop hkind ht with ⟨rfl, rfl⟩ | ⟨Q', rfl, rfl, hth0, hsP, htk0⟩
    · obtain rfl := own_emp_right hzk
      have hjs := own_prod_stop hza hzb ht htok hth
      refine ⟨_, _, _, emp, ⟨⟨_, ht⟩, fun n hn => Finset.mem_union_left _ (Finset.mem_of_mem_erase hn),
        hre, hjs, join_emp _, rfl, he0, fun ℓ => Or.inl ⟨rfl, rfl⟩, fun b => ?_, Or.inl rfl⟩⟩
      by_cases hb : b = s
      · subst hb
        exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl], _, _,
          FMap.val_insert_self _ _ _, Or.inl hth⟩))
      · exact Or.inl (FMap.val_insert_of_ne _ hb _)
    · obtain rfl : _ = Q' := Option.some.inj (htok.symm.trans htk0)
      have hjs := own_prod_stop hza hzb ht htok hth
      refine ⟨_, _, _, _, ⟨⟨_, ht⟩, fun n hn => Finset.mem_union_left _ (Finset.mem_of_mem_erase hn),
        hre, hjs, hzk, rfl, hsub hjs, fun ℓ => Or.inl ⟨rfl, rfl⟩, fun b => ?_,
        Or.inr (Or.inl ⟨_, rfl, htk0, hsP, rfl⟩)⟩⟩
      by_cases hb : b = s
      · subst hb
        exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl], _, _,
          FMap.val_insert_self _ _ _, Or.inr ⟨hth0, hsP, rfl, htk0⟩⟩))
      · exact Or.inl ((FMap.val_insert_of_ne _ hb _).trans (FMap.val_insert_of_ne _ hb _))
  | stopRest ht htok _ hth hjr =>
    rcases own_kind_stop hkind ht with ⟨rfl, rfl⟩ | ⟨Q', rfl, rfl, hth0, hsP, htk0⟩
    · obtain rfl := own_emp_right hzk
      have hjs := own_prod_stopRest hza hzb ht htok hjr
      exact ⟨_, _, _, emp, ⟨⟨_, ht⟩, fun n hn => Finset.mem_union_left _ (Finset.mem_of_mem_erase hn),
        ⟨_, hjr⟩, hjs, join_emp _, rfl, he0, fun ℓ => Or.inl ⟨rfl, rfl⟩, fun b => Or.inl rfl, Or.inl rfl⟩⟩
    · exfalso
      have : (σ₂.th.insert s (Q', ThrE.running)).val s = none := hth
      simp at this
  | ret ht =>
    obtain ⟨rfl, rfl⟩ := own_kind_ret hkind ht
    obtain rfl := own_emp_right hzk
    obtain ⟨o, ho⟩ := own_prod_ret hza hzb ht
    exact ⟨_, _, _, emp, ⟨⟨_, ht⟩, fun n hn => Finset.mem_union_left _ (Finset.mem_of_mem_erase hn),
      hre, ho, join_emp _, rfl, he0, fun ℓ => Or.inl ⟨rfl, rfl⟩, fun b => Or.inl rfl, Or.inl rfl⟩⟩
  | @join a _ _ _ _ _ ht hT =>
    obtain ⟨hT1, hk⟩ := own_kind_join hkind ht
    subst hT1
    obtain ⟨rfl, Q, hth, hsb, X, hX, hX'⟩ := own_prod_join hza hzb ht hT
    rcases hk with rfl | ⟨Q', pq', rfl, hth0, haP⟩
    · obtain rfl := own_emp_right hzk
      refine ⟨_, X, _, emp, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hX', rfl, he0,
        fun ℓ => Or.inl ⟨rfl, rfl⟩, fun b => ?_, Or.inl rfl⟩⟩
      by_cases hb : b = a
      · subst hb
        exact Or.inr (Or.inr (Or.inl (FMap.val_erase_self _ _)))
      · exact Or.inl (FMap.val_erase_of_ne _ hb)
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hth.symm.trans hth0))
      rw [own_emp_right hX'] at hzk
      refine ⟨_, X, _, _, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hzk, rfl, hsub hX,
        fun ℓ => Or.inl ⟨rfl, rfl⟩, fun b => ?_,
        Or.inr (Or.inr (Or.inr ⟨a, _, _, rfl, hth0, haP, FMap.val_erase_self _ _, hsb, rfl⟩))⟩⟩
      by_cases hb : b = a
      · subst hb
        exact Or.inr (Or.inr (Or.inl (FMap.val_erase_self _ _)))
      · exact Or.inl (FMap.val_erase_of_ne _ hb)
  | @detach a _ _ _ _ ht hT =>
    obtain ⟨hT1, hk⟩ := own_kind_detach hkind ht
    subst hT1
    obtain ⟨rfl, Q, e, hth, hsb, X, hX, hX'⟩ := own_prod_detach hza hzb ht hT
    rcases hk with rfl | ⟨Q', e', rfl, hth0, haP⟩
    · obtain rfl := own_emp_right hzk
      refine ⟨_, X, _, emp, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hX', rfl, he0,
        fun ℓ => Or.inl ⟨rfl, rfl⟩, fun b => ?_, Or.inl rfl⟩⟩
      by_cases hb : b = a
      · subst hb
        exact Or.inr (Or.inr (Or.inl (FMap.val_erase_self _ _)))
      · exact Or.inl (FMap.val_erase_of_ne _ hb)
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hth.symm.trans hth0))
      rw [own_emp_right hX'] at hzk
      refine ⟨_, X, _, _, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hzk, rfl, hsub hX,
        fun ℓ => Or.inl ⟨rfl, rfl⟩, fun b => ?_,
        Or.inr (Or.inr (Or.inr ⟨a, _, _, rfl, hth0, haP, FMap.val_erase_self _ _, hsb, rfl⟩))⟩⟩
      by_cases hb : b = a
      · subst hb
        exact Or.inr (Or.inr (Or.inl (FMap.val_erase_self _ _)))
      · exact Or.inl (FMap.val_erase_of_ne _ hb)
  | @destroy ℓ _ _ _ _ _ ht hT =>
    obtain ⟨hT1, hk⟩ := own_kind_destroy hkind ht
    subst hT1
    obtain ⟨rfl, R, hlk, X, hX, hX'⟩ := own_prod_destroy hza hzb ht hT
    rw [own_emp_right hX'] at hzk
    rcases hk with rfl | ⟨R', r', rfl, hl0, hP0⟩
    · obtain rfl := own_emp_right hzk
      refine ⟨_, _, _, emp, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, join_emp _, rfl, he0, fun ℓ' => ?_,
        fun b => Or.inl rfl, Or.inl rfl⟩⟩
      by_cases hne : ℓ' = ℓ
      · subst hne
        exact Or.inr (Or.inr (Or.inl (FMap.val_erase_self _ _)))
      · exact Or.inl ⟨FMap.val_erase_of_ne _ hne, rfl⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hlk.symm.trans hl0))
      have htc : tkn (cell W ℓ (LCell.full true R)) ⊆ tkn P ∪ ∅ := by
        have := hsub hX
        rw [tkn_cell] at this ⊢; assumption
      refine ⟨_, X, _, _, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hzk, rfl, htc, fun ℓ' => ?_,
        fun b => Or.inl rfl,
        Or.inr (Or.inr (Or.inl ⟨ℓ, _, _, rfl, hl0, hP0, FMap.val_erase_self _ _, rfl⟩))⟩⟩
      by_cases hne : ℓ' = ℓ
      · subst hne
        exact Or.inr (Or.inr (Or.inl (FMap.val_erase_self _ _)))
      · exact Or.inl ⟨FMap.val_erase_of_ne _ hne, FMap.val_single_of_ne hne _⟩
  | @newlock _ _ _ _ _ ℓ _ ht hT =>
    obtain ⟨rfl, rfl⟩ := own_kind_plain hkind ht (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    obtain rfl := own_emp_right hzk
    obtain ⟨hlk, rfl, X, hX, hX'⟩ := own_prod_newlock hza hzb ht hT
    refine ⟨_, X, emp, _, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hX', rfl, ?_, fun ℓ' => ?_,
      fun b => Or.inl rfl, Or.inl rfl⟩⟩
    · rw [tkn_cell]
      exact Finset.singleton_subset_iff.2 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · by_cases hne : ℓ' = ℓ
      · subst hne
        exact Or.inr (Or.inl ⟨Finset.mem_singleton_self _, hlk⟩)
      · exact Or.inl ⟨FMap.val_insert_of_ne _ hne _, FMap.val_single_of_ne hne _⟩
  | @acquire ℓ _ _ _ _ _ ht hT =>
    obtain ⟨rfl, rfl⟩ := own_kind_plain hkind ht (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    obtain rfl := own_emp_right hzk
    obtain ⟨cl, hsb, hlk, rfl, X, hX, hX'⟩ := own_prod_acquire hza hzb ht hT
    have htc : tkn (cell W ℓ (cl.setHeld true)) ⊆ tkn P ∪ ∅ := by
      have := hsub hX
      rw [tkn_cell] at this ⊢; assumption
    refine ⟨_, X, _, _, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hX', rfl, htc, fun ℓ' => ?_,
      fun b => Or.inl rfl, Or.inl rfl⟩⟩
    by_cases hne : ℓ' = ℓ
    · subst hne
      exact Or.inr (Or.inr (Or.inr ⟨cl, hsb, Or.inr (FMap.val_insert_self _ _ _)⟩))
    · exact Or.inl ⟨FMap.val_insert_of_ne _ hne _, FMap.val_single_of_ne hne _⟩
  | @release ℓ _ _ _ _ _ ht hT =>
    rcases own_kind_rel hkind ht with ⟨rfl, rfl⟩ | ⟨R, rfl, rfl, hl0, hP0⟩
    · obtain rfl := own_emp_right hzk
      obtain ⟨cl, hh, hsb, hlk, rfl, X, hX, hX'⟩ := own_prod_release hza hzb ht hT
      have htc : tkn (cell W ℓ (cl.setHeld false)) ⊆ tkn P ∪ ∅ := by
        have := hsub hX
        rw [tkn_cell] at this ⊢; assumption
      refine ⟨_, X, _, _, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hX', rfl, htc, fun ℓ' => ?_,
        fun b => Or.inl rfl, Or.inl rfl⟩⟩
      by_cases hne : ℓ' = ℓ
      · subst hne
        exact Or.inr (Or.inr (Or.inr ⟨cl, hsb, Or.inl ⟨hh, ⟨_, FMap.val_insert_self _ _ _⟩, rfl, rfl⟩⟩))
      · exact Or.inl ⟨FMap.val_insert_of_ne _ hne _, FMap.val_single_of_ne hne _⟩
    · obtain rfl := own_emp_right hzk
      obtain ⟨cl, hh, hsb, hlk, rfl, X, hX, hX'⟩ := own_prod_release hza hzb ht hT
      have htc : tkn (cell W ℓ (cl.setHeld false)) ⊆ tkn P ∪ ∅ := by
        have := hsub hX
        rw [tkn_cell] at this ⊢; assumption
      refine ⟨_, X, _, _, ⟨⟨_, ht⟩, own_dom_setThr ht, hre, hX, hX', rfl, htc, fun ℓ' => ?_,
        fun b => Or.inl rfl, Or.inl rfl⟩⟩
      by_cases hne : ℓ' = ℓ
      · subst hne
        exact Or.inr (Or.inr (Or.inr ⟨cl, hsb, Or.inl ⟨hh, ⟨_, FMap.val_insert_self _ _ _⟩, rfl, rfl⟩⟩))
      · exact Or.inl ⟨(FMap.val_insert_of_ne _ hne _).trans (FMap.val_insert_of_ne _ hne _),
          FMap.val_single_of_ne hne _⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_shown_hdl {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {a : 𝔸} (ha : a ∉ x.priv) :
    x.shown.2.1.val a = x.prod.2.1.val a := by
  show (if a ∈ x.priv then none else x.prod.2.1.val a) = _
  rw [ite_eq_right ha]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_shown_run {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {a : 𝔸} (ha : a ∉ x.priv) :
    x.shown.2.2.2.val a = x.prod.2.2.2.val a := by
  show (if a ∈ x.priv then none else x.prod.2.2.2.val a) = _
  rw [ite_eq_right ha]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_shown_cell_out {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸} (h1 : n ∉ x.pool.lk.dom)
    (h2 : n ∉ x.priv) : x.shown.2.2.1.val n = x.prod.2.2.1.val n := by
  show (if n ∈ x.pool.lk.dom \ x.priv then
    (if n ∈ x.priv then none else x.prod.2.2.1.val n).map (fun c => c.setHeld true)
    else if n ∈ x.priv then none else x.prod.2.2.1.val n) = _
  rw [ite_eq_right (fun h => h1 (Finset.mem_sdiff.1 h).1), ite_eq_right h2]

private theorem own_ojoin_none {c : LCell Fml} {y : Option (LCell Fml)} (h : OJoin (some c) y none)
    : False := by
  cases y with
  | none => cases h
  | some b => exact h

private theorem own_ojoin_none' {c : LCell Fml} {y : Option (LCell Fml)} (h : OJoin y (some c) none)
    : False := by
  cases y with
  | none => cases h
  | some b => exact h

private theorem own_cell_up {c cz : LCell Fml} {y : Option (LCell Fml)} (h : OJoin (some c) y (some cz)) :
    cz.fml = c.fml ∧ (c.held = true → cz.held = true) := by
  cases y with
  | none =>
    obtain rfl : cz = c := Option.some.inj (OJoin.none_right_iff.1 h)
    exact ⟨rfl, id⟩
  | some b =>
    obtain ⟨-, h2, -, -, h5⟩ := LCell.cjoin_iff.1 (OJoin.some_iff.1 h)
    exact ⟨h2, fun hc => by rw [h5, hc]; rfl⟩

private theorem own_cell_of_sub {ℓ : 𝔸} {cl : LCell Fml} {P : Part 𝔸 W Fml} (h : Sub (cell W ℓ cl) P) :
    ∃ c, P.2.2.1.val ℓ = some c ∧ c.fml = cl.fml ∧ (cl.held = true → c.held = true) := by
  obtain ⟨r, hr⟩ := h
  have h1 := cells_at (join_comm hr) ℓ
  rw [show (cell W ℓ cl : Part 𝔸 W Fml).2.2.1.val ℓ = some cl from FMap.val_single_self ℓ _] at h1
  cases hP : P.2.2.1.val ℓ with
  | none =>
    rw [hP] at h1
    exact (own_ojoin_none h1).elim
  | some c =>
    rw [hP] at h1
    exact ⟨c, rfl, own_cell_up h1⟩

omit [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_fit_cell {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml}
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hfit : FitsAt sem σ g z) (hg : g.2 = y.shown.2)
    {ℓ : 𝔸} {cl : LCell Fml} (hℓ : ℓ ∉ y.priv) (hsub : Sub (cell W ℓ cl) y.prod) (hh : cl.held = true) :
    σ.lk.val ℓ = some (cl.fml, .held) := by
  obtain ⟨c, hc, hcf, hch⟩ := own_cell_of_sub hsub
  have hsh : ∃ c', g.2.2.1.val ℓ = some c' ∧ c'.fml = cl.fml ∧ c'.held = true := by
    rw [show g.2.2.1 = y.shown.2.2.1 from congrArg (fun t : Tok 𝔸 Fml => t.2.1) hg]
    by_cases hd : ℓ ∈ y.pool.lk.dom
    · rw [LzSt.shown_cell y hd hℓ, hc]
      exact ⟨_, rfl, by rw [LCell.setHeld_fml, hcf], rfl⟩
    · rw [own_shown_cell_out y hd hℓ, hc]
      exact ⟨c, rfl, hcf, hch hh⟩
  obtain ⟨c', hgc, hcf', hch'⟩ := hsh
  obtain ⟨R, -, hjz⟩ := Cfg.take_env hfit.prod
  have h1 := cells_at hjz ℓ
  rw [hgc, hfit.agree.cells ℓ] at h1
  cases hl : σ.lk.val ℓ with
  | none =>
    rw [hl] at h1
    exact (own_ojoin_none h1).elim
  | some e =>
    rw [hl] at h1
    obtain ⟨e1, e2⟩ := own_cell_up h1
    obtain ⟨R₀, e₀⟩ := e
    have hR₀ : R₀ = cl.fml := e1.trans hcf'
    have hE : e₀.isHeld = true := e2 hch'
    cases e₀ with
    | free r => exact absurd hE (by simp [LockE.isHeld])
    | held => rw [hR₀]

omit [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_fit_run {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml}
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hfit : FitsAt sem σ g z) (hg : g.2 = y.shown.2)
    {a : 𝔸} {Q : Fml} (ha : a ∉ y.priv) (hsub : Sub (runTok W a Q) y.prod) :
    σ.th.val a = none ∨ σ.th.val a = some (Q, .running) := by
  have hgr : g.2.2.2.val a = some ⟨Q⟩ := by
    rw [show g.2.2.2 = y.shown.2.2.2 from congrArg (fun t : Tok 𝔸 Fml => t.2.2) hg,
      own_shown_run y ha]
    exact runTok_sub hsub
  obtain ⟨R, -, hjz⟩ := Cfg.take_env hfit.prod
  have hz : z.2.2.2.val a = some ⟨Q⟩ := run_mono ⟨R, join_comm hjz⟩ hgr
  cases hth : σ.th.val a with
  | none => exact Or.inl rfl
  | some e =>
    obtain ⟨Q', e'⟩ := e
    cases e' with
    | running =>
      have := hfit.agree.runs a Q' hth
      rw [hz] at this
      cases this
      exact Or.inr rfl
    | stopped pq =>
      have := hfit.agree.stopped a Q' pq hth
      rw [hz] at this
      cases this

omit [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_fit_hdl {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml}
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hfit : FitsAt sem σ g z) (hg : g.2 = y.shown.2)
    {a : 𝔸} {Q : Fml} (ha : a ∉ y.priv) (hsub : Sub (hdl W a Q) y.prod) : σ.th.val a ≠ none := by
  have hgr : g.2.1.val a = some ⟨Q⟩ := by
    rw [show g.2.1 = y.shown.2.1 from congrArg (fun t : Tok 𝔸 Fml => t.1) hg, own_shown_hdl y ha]
    exact hdl_sub hsub
  obtain ⟨R, -, hjz⟩ := Cfg.take_env hfit.prod
  have hd : a ∈ z.2.1.dom := by
    rw [FMap.join_dom (part_join_iff.1 hjz).2.1]
    exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hgr)
  intro hn
  have := hfit.agree.hdls a
  rw [hn] at this
  exact (FMap.not_mem_dom_iff.2 this) hd

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem own_k0 {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {P₀ B : Finset 𝔸} {s : 𝔸}
    {k₀ P g₁' p X A A'' : Part 𝔸 W Fml}
    (hS : OwnSum σ₂ P₀ s B σ₂' k₀ P g₁' p X A A'') :
    k₀.1 = emp ∧
    (∀ ℓ ∈ k₀.2.2.1.dom, ∃ R r, k₀.2.2.1.val ℓ = some (LCell.full true R) ∧
      σ₂.lk.val ℓ = some (R, .free r) ∧ ℓ ∉ P₀ ∧ σ₂'.lk.val ℓ = none) ∧
    (∀ a ∈ k₀.2.1.dom, ∃ Q e, σ₂.th.val a = some (Q, e) ∧ a ∉ P₀ ∧ σ₂'.th.val a = none ∧
      Sub (hdl W a Q) p ∧ B = ∅) ∧
    Disjoint (tkn k₀) (P₀ ∪ B) := by
  rcases hS.k0 with rfl | ⟨Q, rfl, -, hsP, rfl⟩ | ⟨ℓ, R, r, rfl, hl, hP, hl', rfl⟩ |
    ⟨a, Q, e, rfl, hth, haP, hth', hsb, rfl⟩
  · refine ⟨rfl, fun ℓ h => by simp [part_emp] at h, fun a h => by simp [part_emp] at h, ?_⟩
    rw [tkn_emp]
    exact Finset.disjoint_empty_left _
  · refine ⟨rfl, fun ℓ h => by simp [runTok] at h, fun a h => by simp [runTok] at h, ?_⟩
    simp [tkn, runTok, hsP]
  · refine ⟨rfl, fun ℓ' h => ?_, fun a h => by simp [cell] at h, ?_⟩
    · simp [cell] at h
      subst h
      exact ⟨R, r, FMap.val_single_self _ _, hl, hP, hl'⟩
    · rw [tkn_cell]
      simp [hP]
  · refine ⟨rfl, fun ℓ h => by simp [hdl] at h, fun a' h => ?_, ?_⟩
    · simp [hdl] at h
      subst h
      exact ⟨Q, e, hth, haP, hth', hsb, rfl⟩
    · simp [tkn, hdl, haP]

private theorem own_rel_cell {x : Option (LCell Fml)} {cl : LCell Fml} {cP cg : Option (LCell Fml)}
    (hh : cl.held = true) (h1 : OJoin x (some cl) cP) (h2 : OJoin x (some (cl.setHeld false)) cg) :
    ∃ c, cg = some c ∧ c.held = false := by
  cases x with
  | none => exact ⟨_, h2, rfl⟩
  | some x =>
    obtain ⟨c1, hc1, -⟩ := OJoin.some_some_iff.1 h1
    obtain ⟨-, -, -, h4, -⟩ := LCell.cjoin_iff.1 hc1
    have hx : x.held = false := by
      cases hxh : x.held
      · rfl
      · exact (h4 ⟨hxh, hh⟩).elim
    obtain ⟨c2, hc2, rfl⟩ := OJoin.some_some_iff.1 h2
    obtain ⟨-, -, -, -, h5⟩ := LCell.cjoin_iff.1 hc2
    exact ⟨c2, rfl, by rw [h5, hx]; rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem own_dom_eq {β : Type*} {m m' : FMap 𝔸 β} {n : 𝔸} (h : m.val n = m'.val n) (hn : n ∈ m.dom) :
    n ∈ m'.dom := by
  obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hn
  rw [h] at hv
  exact FMap.mem_dom_of_eq_some hv

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem own_dom_none {β : Type*} {m : FMap 𝔸 β} {n : 𝔸} (h : m.val n = none) (hn : n ∈ m.dom)
    : False := by
  obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hn
  rw [h] at hv
  cases hv

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem own_tkn_hdls {p : Part 𝔸 W Fml} {n : 𝔸} (h : n ∈ p.2.1.dom) : n ∈ tkn p :=
  Finset.mem_union_left _ (Finset.mem_union_left _ h)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem own_tkn_cells {p : Part 𝔸 W Fml} {n : 𝔸} (h : n ∈ p.2.2.1.dom) : n ∈ tkn p :=
  Finset.mem_union_left _ (Finset.mem_union_right _ h)

theorem proof_backInv_thr_own (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸}
    (hkind : OwnKind y.pool y.priv s T₁ k₀)
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)) (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁) :
    BackInvRestAt M sem E own G gh D σ g z y B N (.quiet : MvLbl 𝔸 W Fml Z) σ₁ g₁
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) := by
  intro hI hDσ hDy hfit hlw hlw' hmv hfit₁ hBD hout hout₁ hg hg₁
  cases hmv with
  | quiet hq =>
  obtain ⟨p, X, A, A'', hS⟩ := own_sum hkind hst hna hj hprod hI.prodOk
  obtain ⟨c, hs⟩ := hS.thr
  obtain ⟨hk1, hkc, hkh, hkt⟩ := own_k0 hS
  have hBD' : Disjoint B D := hBD.mono_right Finset.subset_union_left
  have hBs : Disjoint B y.seen := hBD'.mono_right hI.seenD
  have hBw : Disjoint B y.wait := hBs.mono_right hI.seenWait
  obtain ⟨-, -, -, hfS, hpS⟩ := LibSt.supports_iff.1 hI.seenEnv
  have hσD := Cfg.supports_iff.1 hDσ
  have hpoolD : σ.pool.dom ⊆ D := FMap.dom_subset_of_supports hσD.2.1
  have hlkD : σ.lk.dom ⊆ D :=
    FMap.dom_subset_of_supports (fun π hπ => congrArg Tbl.lk (hσD.1 π hπ))
  have hthD : σ.th.dom ⊆ D :=
    FMap.dom_subset_of_supports (fun π hπ => congrArg Tbl.th (hσD.1 π hπ))
  have hyS := Cfg.supports_iff.1 hI.seenPool
  obtain ⟨r₀, hr₀⟩ := hI.parkRest
  have hpkS : tkn y.park ⊆ y.seen :=
    (tkn_subset_of_join (join_comm hr₀)).trans (tkn_subset_of_supports hyS.2.2.2.1)
  have hBk : Disjoint B (tkn y.park) := hBs.mono_right hpkS
  have hPp : Sub p y.prod := own_thr_sub hI.prodOk hs
  have htg : tkn g₁' ⊆ tkn y.prod ∪ B := by
    rw [tkn_join' hS.jA']
    exact Finset.union_subset ((tkn_subset_of_join hS.jA).trans Finset.subset_union_left) hS.tkn'
  have hoE : own (emp : W) = ∅ := Finset.subset_empty.1 ((H.ownSupp _).trans (by rw [supp_emp]))
  have hog : own g₁'.1 ⊆ own y.prod.1 := fun n hn => by
    rcases Finset.mem_union.1 (H.ownJoin _ _ _ (part_join_iff.1 hS.jA').1 hn) with h | h
    · exact H.ownSub _ _ _ (part_join_iff.1 hS.jA).1 h
    · rw [hS.emp', hoE] at h
      exact absurd h (Finset.notMem_empty _)
  -- the new entries
  have hnew : ∀ n ∈ σ₂'.lk.dom ∪ σ₂'.th.dom,
      n ∈ y.pool.lk.dom ∪ y.pool.th.dom ∨ n ∈ B ∨ n ∈ tkn y.prod := by
    intro n hn
    rcases Finset.mem_union.1 hn with hn | hn
    · rcases hS.lk n with ⟨h, -⟩ | ⟨h, -⟩ | h | ⟨cl, hsb, -⟩
      · exact Or.inl (Finset.mem_union_left _ (own_dom_eq h hn))
      · exact Or.inr (Or.inl h)
      · exact (own_dom_none h hn).elim
      · refine Or.inr (Or.inr (own_tkn_sub (own_sub_trans hsb hPp) ?_))
        rw [tkn_cell]
        exact Finset.mem_singleton_self _
    · rcases hS.th n with h | h | h | ⟨rfl, -, Q, pq, -, h | ⟨-, -, -, htk⟩⟩
      · exact Or.inl (Finset.mem_union_right _ (own_dom_eq h hn))
      · exact Or.inr (Or.inl h)
      · exact (own_dom_none h hn).elim
      · exact Or.inl (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some h))
      · refine Or.inr (Or.inr (own_tkn_sub (own_tok_sub hI.prodOk htk) ?_))
        simp [tkn, runTok]
  obtain ⟨hT1s, hk0s⟩ := hsup y.seen hI.seenPool
  have hσ' : Supports (↑(y.seen ∪ B) : Set 𝔸) σ₂' :=
    hst.supports_made H.w1 H.noInv H.pers (Cfg.supports_withTbl hI.seenPool hT1s)
      (fun k v κ p' h => absurd h (hna k v κ p'))
  have hW' := part_W1 (Fml := Fml) H.w1
  have hr' : Supports (↑(y.seen ∪ B) : Set 𝔸) r' := by
    refine supports_iff_supp.2 ?_
    rw [hW' _ _ _ hj]
    exact Finset.union_subset (Cfg.supp_rest hσ') (hk0s.trans Finset.subset_union_left)
  have hpool' := Cfg.supports_setRest hσ' hr'
  have hdt : ∀ {T : Finset 𝔸}, Disjoint (tkn y.prod) T → Disjoint B T → Disjoint (tkn g₁') T :=
    fun hd1 hd2 => Finset.disjoint_of_subset_left htg (Finset.disjoint_union_left.2 ⟨hd1, hd2⟩)
  -- a plain stop of a thread that is no entry of the rest: impossible
  have hnostop : ∀ {Q : Fml}, y.pool.th.val s = some (Q, .running) → s ∉ y.priv → False := by
    intro Q h hp1
    obtain ⟨-, -, Q', p', h3, -⟩ := hI.cpTh s (FMap.mem_dom_of_eq_some h) hp1
    rw [h] at h3
    cases h3
  have hcpF : ∀ ℓ R r, σ₂'.lk.val ℓ = some (R, .free r) → ℓ ∉ y.priv ∪ B →
      ∃ cl : LCell Fml, g₁'.2.2.1.val ℓ = some cl ∧ cl.held = false := by
    intro ℓ R r h hp
    have hp1 : ℓ ∉ y.priv := fun h' => hp (Finset.mem_union_left _ h')
    rcases hS.lk ℓ with ⟨h1, h2⟩ | ⟨h1, -⟩ | h1 | ⟨cl, -, ⟨hh, -, rfl, rfl⟩ | h1⟩
    · have h' : y.pool.lk.val ℓ = some (R, .free r) := by rw [← h1]; exact h
      obtain ⟨c₀, hc₀, hc₀h⟩ := hI.cpFree ℓ R r h' hp1
      have hgX : g₁'.2.2.1.val ℓ = X.2.2.1.val ℓ := cell_eq_of_none hS.jA' h2
      have hsh := congrArg (fun t : Tok 𝔸 Fml => t.2.1.val ℓ) hshown
      rw [LzSt.shown_cell _ (show ℓ ∈ σ₂'.lk.dom from FMap.mem_dom_of_eq_some h) hp,
        LzSt.shown_cell y (FMap.mem_dom_of_eq_some h') hp1, hc₀] at hsh
      cases hgc : g₁'.2.2.1.val ℓ with
      | none =>
        change Option.map _ (g₁'.2.2.1.val ℓ) = _ at hsh
        rw [hgc] at hsh
        cases hsh
      | some cg =>
        have h3 := cells_at hS.jA ℓ
        rw [← hgX, hgc, hc₀] at h3
        exact ⟨cg, rfl, held_false_of_ojoin h3 hc₀h⟩
    · exact absurd (Finset.mem_union_right _ h1) hp
    · rw [h1] at h
      cases h
    · have h3 := cells_at hS.jA ℓ
      have h4 := cells_at hS.jA' ℓ
      rw [show (cell W ℓ cl : Part 𝔸 W Fml).2.2.1.val ℓ = some cl from FMap.val_single_self ℓ _] at h3
      rw [show (cell W ℓ (cl.setHeld false) : Part 𝔸 W Fml).2.2.1.val ℓ = some (cl.setHeld false) from
        FMap.val_single_self ℓ _] at h4
      exact own_rel_cell hh h3 h4
    · rw [h1] at h
      cases h
  refine {
    prodOk := hprod
    libProd := hI.libProd
    libFix := (let ⟨s₀, h1, h2, h3, h4⟩ := hI.libFix; ⟨s₀, h1, h2, h3.trans Finset.subset_union_left, h4⟩)
    libThr := hI.libThr
    ownWait := by
      rw [Finset.disjoint_left]
      intro n hn hw
      rcases hnew n hn with h | h | h
      · exact Finset.disjoint_left.1 hI.ownWait h hw
      · exact Finset.disjoint_left.1 hBw h hw
      · exact Finset.disjoint_left.1 hI.tkWait h hw
    tkWait := hdt hI.tkWait hBw
    privWait := Finset.disjoint_union_left.2 ⟨hI.privWait, hBw⟩
    seenG := hI.seenG.trans Finset.subset_union_left
    seenD := Finset.union_subset (hI.seenD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (hst.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left))
    seenPool := hpool'
    seenProd := Cfg.supports_prod hpool'
      ((lib_part_supports hI.seenEnv).mono (Finset.coe_subset.2 Finset.subset_union_left)) hprod
    seenEnv := hI.seenEnv.mono (Finset.coe_subset.2 Finset.subset_union_left)
    seenWait := hI.seenWait.trans Finset.subset_union_left
    seenPriv := Finset.union_subset_union hI.seenPriv subset_rfl
    conf := hI.conf
    libConf := hI.libConf
    noOwn := Finset.disjoint_of_subset_left hog hI.noOwn
    parkHeap := by
      have h := (part_join_iff.1 hjk).1
      rw [hI.parkHeap, hk1] at h
      exact join_func h (join_emp emp)
    cpLk := by
      intro ℓ R r h hp
      change σ₂'.lk.val ℓ = _ at h
      have hp1 : ℓ ∉ y.priv := fun h' => hp (Finset.mem_union_left _ h')
      rcases hS.lk ℓ with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | ⟨cl, hsb, ⟨hh, ⟨r₁, h1⟩, -, -⟩ | h1⟩
      · rw [h1] at h
        exact hI.cpLk ℓ R r h hp1
      · exact absurd (Finset.mem_union_right _ h1) hp
      · rw [h1] at h
        cases h
      · rw [h1] at h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        exact own_fit_cell hfit hg hp1 (own_sub_trans hsb hPp) hh
      · rw [h1] at h
        cases h
    cpFree := fun ℓ R r h hp => hcpF ℓ R r h hp
    deadLk := by
      intro ℓ hℓ
      change ℓ ∈ k'.2.2.1.dom at hℓ
      change ℓ ∉ σ₂'.lk.dom ∧ _
      rw [FMap.join_dom (part_join_iff.1 hjk).2.2.1] at hℓ
      rcases Finset.mem_union.1 hℓ with hℓ | hℓ
      · obtain ⟨h1, R, h2⟩ := hI.deadLk ℓ hℓ
        refine ⟨fun hm => ?_, R, h2⟩
        obtain ⟨R', hR'⟩ := hI.parkLk ℓ hℓ
        rcases hS.lk ℓ with ⟨h3, -⟩ | ⟨h3, -⟩ | h3 | ⟨cl, hsb, -⟩
        · exact h1 (own_dom_eq h3 hm)
        · exact Finset.disjoint_left.1 hBk h3 (own_tkn_cells hℓ)
        · exact own_dom_none h3 hm
        · obtain ⟨e, he⟩ := park_apart hI hs
          obtain ⟨cp, hcp, -⟩ := own_cell_of_sub hsb
          exact no_two_cells he hcp hR'
      · obtain ⟨R, r, -, hl, hP0, hl'⟩ := hkc ℓ hℓ
        exact ⟨fun hm => own_dom_none hl' hm, R, hI.cpLk ℓ R r hl hP0⟩
    cpTh := by
      intro a ha hp
      change a ∈ σ₂'.th.dom at ha
      have hp1 : a ∉ y.priv := fun h' => hp (Finset.mem_union_left _ h')
      have hpB : a ∉ B := fun h' => hp (Finset.mem_union_right _ h')
      change a ∉ σ.pool.dom ∧ a ∉ σ₂'.pool.dom ∧ ∃ Q p, σ₂'.th.val a = some (Q, .stopped p) ∧ _
      rcases hS.th a with h | h | h | ⟨rfl, hns, Q, pq, h1, h2 | ⟨-, hsP, -, htk⟩⟩
      · obtain ⟨h1, h2, Q, p', h3, h4⟩ := hI.cpTh a (own_dom_eq h ha) hp1
        refine ⟨h1, fun hm => ?_, Q, p', h.trans h3, h4⟩
        rcases Finset.mem_union.1 (hS.dom hm) with hm | hm
        exacts [h2 hm, hpB hm]
      · exact absurd h hpB
      · exact (own_dom_none h ha).elim
      · exact (hnostop h2 hp1).elim
      · exact ⟨fun hm => Finset.disjoint_left.1 hI.restThr (FMap.mem_dom_of_eq_some hs)
          (Finset.mem_union_left _ hm), hns, Q, pq, h1,
          own_fit_run hfit hg hsP (own_tok_sub hI.prodOk htk)⟩
    deadTh := by
      intro a ha
      change a ∈ k'.2.1.dom at ha
      change a ∉ σ₂'.th.dom ∧ _
      rw [FMap.join_dom (part_join_iff.1 hjk).2.1] at ha
      rcases Finset.mem_union.1 ha with ha | ha
      · obtain ⟨h1, Q, h2⟩ := hI.deadTh a ha
        refine ⟨fun hm => ?_, Q, h2⟩
        rcases hS.th a with h | h | h | ⟨rfl, -, Q', pq, -, h3 | -⟩
        · exact h1 (own_dom_eq h hm)
        · exact Finset.disjoint_left.1 hBk h (own_tkn_hdls ha)
        · exact own_dom_none h hm
        · exact h1 (FMap.mem_dom_of_eq_some h3)
        · exact (hI.deadThr _ ha).2 (FMap.mem_dom_of_eq_some hs)
      · obtain ⟨Q, e, hth0, haP, hth', hsb, -⟩ := hkh a ha
        refine ⟨fun hm => own_dom_none hth' hm, ?_⟩
        obtain ⟨-, -, Q', p', -, h4 | h4⟩ := hI.cpTh a (FMap.mem_dom_of_eq_some hth0) haP
        · exact absurd h4 (own_fit_hdl hfit hg haP (own_sub_trans hsb hPp))
        · exact ⟨Q', h4⟩
    deadThr := by
      intro a ha
      change a ∈ k'.2.1.dom at ha
      change a ∉ σ.pool.dom ∧ a ∉ σ₂'.pool.dom
      rw [FMap.join_dom (part_join_iff.1 hjk).2.1] at ha
      rcases Finset.mem_union.1 ha with ha | ha
      · obtain ⟨h1, h2⟩ := hI.deadThr a ha
        refine ⟨h1, fun hm => ?_⟩
        rcases Finset.mem_union.1 (hS.dom hm) with hm | hm
        exacts [h2 hm, Finset.disjoint_left.1 hBk hm (own_tkn_hdls ha)]
      · obtain ⟨Q, e, hth0, haP, -, -, hB0⟩ := hkh a ha
        obtain ⟨h1, h2, -⟩ := hI.cpTh a (FMap.mem_dom_of_eq_some hth0) haP
        refine ⟨h1, fun hm => ?_⟩
        rcases Finset.mem_union.1 (hS.dom hm) with hm | hm
        · exact h2 hm
        · rw [hB0] at hm
          exact absurd hm (Finset.notMem_empty _)
    privApart := Finset.disjoint_union_left.2 ⟨hI.privApart, hBD'.mono_right (Finset.union_subset hlkD hthD)⟩
    libPrivApart := hI.libPrivApart
    pcFree := hI.pcFree
    pcD := hI.pcD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    pcApart := by
      rw [Finset.disjoint_left]
      intro n hPc hn
      have hnB : n ∉ B := fun h => Finset.disjoint_left.1 hBD' h (hI.pcD hPc)
      have hnP : n ∉ tkn y.prod := fun h => Finset.disjoint_left.1 hI.tsEnv h (Finset.mem_union_left _ hPc)
      have hold := Finset.disjoint_left.1 hI.pcApart hPc
      simp only [Finset.mem_union] at hn
      rcases hn with ((((h | h) | h | h) | h) | h) | h
      · rcases hnew n (Finset.mem_union_left _ h) with h' | h' | h'
        · rcases Finset.mem_union.1 h' with h' | h' <;> exact hold (by simp [h'])
        · exact hnB h'
        · exact hnP h'
      · rcases hnew n (Finset.mem_union_right _ h) with h' | h' | h'
        · rcases Finset.mem_union.1 h' with h' | h' <;> exact hold (by simp [h'])
        · exact hnB h'
        · exact hnP h'
      · exact hold (by simp [h])
      · exact hnB h
      · exact hold (by simp [h])
      · exact hold (by simp [h])
      · exact hold (by simp [h])
    tokOut := hI.tokOut
    tsLkOut := hI.tsLkOut
    tsThOut := hI.tsThOut
    tsOld := hI.tsOld
    tsEnv := hdt hI.tsEnv (Finset.disjoint_union_right.2 ⟨hBD'.mono_right hI.pcD, hBs.mono_right hpS⟩)
    privThr := Finset.disjoint_union_left.2 ⟨hI.privThr, hBD'.mono_right hpoolD⟩
    parkRest := by
      obtain ⟨q, hq'⟩ := hS.rest
      obtain ⟨u, -, hu2⟩ := join_assoc' hq' hr₀
      obtain ⟨bc, hbc, hbc'⟩ := join_assoc hu2 hj
      rw [join_func hbc hjk] at hbc'
      exact ⟨u, hbc'⟩
    parkLk := by
      intro ℓ hℓ
      change ℓ ∈ k'.2.2.1.dom at hℓ
      change ∃ R, k'.2.2.1.val ℓ = _
      have h1 := cells_at hjk ℓ
      cases hpk : y.park.2.2.1.val ℓ with
      | none =>
        rw [hpk] at h1
        have h2 := OJoin.none_left_iff.1 h1
        obtain ⟨R, -, hR, -⟩ := hkc ℓ (own_dom_eq h2 hℓ)
        exact ⟨R, h2.trans hR⟩
      | some cp =>
        obtain ⟨R, hR⟩ := hI.parkLk ℓ (FMap.mem_dom_of_eq_some hpk)
        rw [hpk] at hR h1
        cases hk0 : k₀.2.2.1.val ℓ with
        | none =>
          rw [hk0] at h1
          exact ⟨R, (OJoin.none_right_iff.1 h1).trans hR⟩
        | some ck =>
          obtain ⟨R', -, hR', -⟩ := hkc ℓ (FMap.mem_dom_of_eq_some hk0)
          rw [hk0] at hR' h1
          rw [hR'] at h1
          obtain ⟨cz, hc, -⟩ := OJoin.some_some_iff.1 h1
          exact (LCell.not_cjoin_full hc).elim
    parkPriv := by
      rw [tkn_join' hjk]
      exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hI.parkPriv, hBk.symm⟩, hkt⟩
    bdWait := hI.bdWait
    tsLkOld := hI.tsLkOld
    tsThOld := hI.tsThOld
    shWait := by rw [hshown]; exact hI.shWait
    cpRun := by
      intro a ha hp
      change a ∈ σ₂'.th.dom at ha
      change a ∈ k'.2.2.2.dom
      rw [FMap.join_dom (part_join_iff.1 hjk).2.2.2]
      have hp1 : a ∉ y.priv := fun h' => hp (Finset.mem_union_left _ h')
      have hpB : a ∉ B := fun h' => hp (Finset.mem_union_right _ h')
      rcases hS.th a with h | h | h | ⟨rfl, -, Q, pq, -, h2 | ⟨-, -, hk, -⟩⟩
      · exact Finset.mem_union_left _ (hI.cpRun a (own_dom_eq h ha) hp1)
      · exact absurd h hpB
      · exact (own_dom_none h ha).elim
      · exact (hnostop h2 hp1).elim
      · rw [hk]
        exact Finset.mem_union_right _ (by simp [runTok])
    deadRun := by
      intro a ha
      change a ∈ k'.2.1.dom at ha
      change a ∈ k'.2.2.2.dom
      rw [FMap.join_dom (part_join_iff.1 hjk).2.1] at ha
      rw [FMap.join_dom (part_join_iff.1 hjk).2.2.2]
      rcases Finset.mem_union.1 ha with ha | ha
      · exact Finset.mem_union_left _ (hI.deadRun a ha)
      · obtain ⟨Q, e, hth0, haP, -⟩ := hkh a ha
        exact Finset.mem_union_left _ (hI.cpRun a (FMap.mem_dom_of_eq_some hth0) haP)
    tkFree := hdt hI.tkFree (hBs.mono_right hfS)
    gFree := hI.gFree
    restThr := by
      rw [Finset.disjoint_left]
      intro n hn h2
      rcases Finset.mem_union.1 (hS.dom hn) with h | h
      · exact Finset.disjoint_left.1 hI.restThr h h2
      · rcases Finset.mem_union.1 h2 with h2 | h2
        · exact Finset.disjoint_left.1 hBD' h (hpoolD h2)
        · exact Finset.disjoint_left.1 hBw h h2
    libTok := hI.libTok
    libPrivThr := hI.libPrivThr
    libOld := hI.libOld }

end

end SSA.V292a0645.SC.Pool
