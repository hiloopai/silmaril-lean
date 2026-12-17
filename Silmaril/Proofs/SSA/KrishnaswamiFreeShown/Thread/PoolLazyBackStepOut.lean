module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStepOut.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem thr_env_join {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) :
    ∃ w, Join p g w := by
  obtain ⟨e, E, -, hje, -, hiE⟩ := BigJoin.take2 (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
    Cfg.env_mem_slots (by simp) hF.prod
  rw [Cfg.part_thr_of ht] at hiE
  obtain ⟨w, hw, -⟩ := join_assoc' hiE hje
  exact ⟨w, hw⟩

private theorem back_ent_lk {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE g z p p' : Part 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) (hfit : FitsAt sem σ g z)
    (hsh : g.2 = (LzSt.shown x).2) (ht : σ.pool.val t = some (c, p)) (hact : TAct sem σ.toTbl p l T' p')
    (hlk : (Lbl.isLk l) = true) (hmade : l.made = ∅) :
    ((bdPerm pre • x.pool).lk.val (Lbl.ent l) = none ∨
      ∃ e, (bdPerm pre • x.pool).lk.val (Lbl.ent l) = some e ∧ e.2.isHeld = true) ∧
      (Lbl.ent l) ∉ x.park.2.2.1.dom := by
  have hfx := (hI.fix_own hP).1
  have hpriv : (Lbl.ent l) ∉ x.priv := fun h => Finset.disjoint_left.1 hI.privApart h
    ((TAct.ent_mem hact) hmade)
  -- the own table at a lock that the table of the pool has free
  have hfree : ∀ R r, σ.lk.val (Lbl.ent l) = some (R, .free r) →
      ((bdPerm pre • x.pool).lk.val (Lbl.ent l) = none ∨
        ∃ e, (bdPerm pre • x.pool).lk.val (Lbl.ent l) = some e ∧ e.2.isHeld = true) ∧
        (Lbl.ent l) ∉ x.park.2.2.1.dom := by
    intro R r hl
    refine ⟨?_, fun hm => ?_⟩
    · rw [hfx]
      cases hx : x.pool.lk.val (Lbl.ent l) with
      | none => exact Or.inl rfl
      | some e =>
        obtain ⟨R', e'⟩ := e
        cases e' with
        | free r' =>
          have := hI.cpLk _ R' r' hx hpriv
          rw [hl] at this
          cases this
        | held => exact Or.inr ⟨_, rfl, rfl⟩
    · obtain ⟨-, R', hR'⟩ := hI.deadLk _ hm
      rw [hl] at hR'
      cases hR'
  cases hact with
  | fork => simp [Lbl.isLk] at hlk
  | stop => simp [Lbl.isLk] at hlk
  | join => simp [Lbl.isLk] at hlk
  | detach => simp [Lbl.isLk] at hlk
  | newlock => simp [Lbl.made] at hmade
  | acquire ℓ cl r hh hj hl => exact hfree _ _ hl
  | destroy ℓ R r hj hl => exact hfree _ _ hl
  | release ℓ cl pR hh hj hl =>
    simp only [Lbl.ent] at hpriv ⊢
    -- the child has a held cell of the lock, and it joins with the part shown
    obtain ⟨cp, hcp, hcph⟩ := held_sub (Sub.of_join_right hj)
      (show (cell W ℓ cl).2.2.1.val ℓ = some cl from FMap.val_single_self ℓ _) hh
    obtain ⟨w, hw⟩ := thr_env_join hfit ht
    have hpg := cells_at hw ℓ
    rw [hcp] at hpg
    have hg3 : g.2.2.1 = (LzSt.shown x).2.2.1 := congrArg (fun q => q.2.1) hsh
    rw [hg3] at hpg
    refine ⟨?_, fun hm => ?_⟩
    · rw [hfx]
      cases hx : x.pool.lk.val ℓ with
      | none => exact Or.inl rfl
      | some e =>
        obtain ⟨R', e'⟩ := e
        cases e' with
        | free r' =>
          exfalso
          obtain ⟨cl', hcl', -⟩ := hI.cpFree _ R' r' hx hpriv
          rw [LzSt.shown_cell x hx rfl hpriv, hcl'] at hpg
          exact held_clash hpg hcph rfl
        | held => exact Or.inr ⟨_, rfl, rfl⟩
    · obtain ⟨R', hR'⟩ := hI.parkLk _ hm
      obtain ⟨hnl, -⟩ := hI.deadLk _ hm
      obtain ⟨c', hc', hc'h⟩ := held_sub hI.park_sub hR' rfl
      rw [LzSt.shown_cell_out x hnl hpriv, hc'] at hpg
      exact held_clash hpg hcph hc'h

private theorem back_ent_th {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE g z p p' : Part 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {σ' : Cfg 𝔸 S W Fml Y} {g' z' : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) (hfit : FitsAt sem σ g z)
    (hsh : g.2 = (LzSt.shown x).2) (ht : σ.pool.val t = some (c, p)) (hact : TAct sem σ.toTbl p l T' p')
    (hlk : (Lbl.isLk l) = false) (hmade : l.made = ∅) (hpl : l.plain) (hnin : (Lbl.ent l) ∉ gh.Pc)
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ') (hF' : FitsAt sem σ' g' z')
    (hz'h : ∀ R : Fml, p.2.1.val (Lbl.ent l) = some ⟨R⟩ → z'.2.1.val (Lbl.ent l) = some ⟨R⟩) :
    (σ'.th.val (Lbl.ent l) = σ.th.val (Lbl.ent l) ∨ ((∃ a, l = .detach a) ∧ ∃ R e e₂,
      σ.th.val (Lbl.ent l) = some (R, e) ∧ σ'.th.val (Lbl.ent l) = some (R, e₂) ∧ e₂.part = emp)) ∧
      ((Lbl.ent l) ∈ x.pool.th.dom → ((x.pool.th.val (Lbl.ent l)).map fun e => e.2.part).getD emp = emp) := by
  have hfx := (hI.fix_own hP).2
  have hpriv : (Lbl.ent l) ∉ x.priv := fun h => Finset.disjoint_left.1 hI.privApart h
    ((TAct.ent_mem hact) hmade)
  cases hact with
  | fork => simp [Lbl.made] at hmade
  | stop => exact hpl.elim
  | newlock => simp [Lbl.isLk] at hlk
  | acquire => simp [Lbl.isLk] at hlk
  | release => simp [Lbl.isLk] at hlk
  | destroy => simp [Lbl.isLk] at hlk
  | join a R pq hj ha =>
    simp only [Lbl.ent] at hpriv hnin hz'h ⊢
    have hnd : a ∉ x.pool.th.dom := fun hm => by
      obtain ⟨-, -, R₀, p₀, -, hσ⟩ := hI.cpTh a hm hpriv
      rw [ha] at hσ
      rcases hσ with h | h <;> cases h
    have hρ : (bdPerm pre • x.pool).th.val a = none := by
      rw [hfx, FMap.val_eq_none hnd]; rfl
    refine ⟨Or.inl ?_, fun h => absurd h hnd⟩
    rw [hTbl.th a, ite_eq_right (FMap.not_mem_dom_iff.2 hρ)]
    refine ite_eq_right fun h => ?_
    rcases h with h | h
    · exact hnin h
    · obtain ⟨-, R', hR'⟩ := hI.deadTh a h
      rw [ha] at hR'
      cases hR'
  | detach a R e hj hQ ha he =>
    simp only [Lbl.ent] at hpriv hnin hz'h ⊢
    have hpa : p.2.1.val a = some ⟨R⟩ := hdl_sub (Sub.of_join_right hj)
    by_cases hnd : a ∈ x.pool.th.dom
    · obtain ⟨-, -, R', p₀, hx, hσ⟩ := hI.cpTh a hnd hpriv
      rw [ha] at hσ
      rcases hσ with h | h
      · cases h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hρ : (bdPerm pre • x.pool).th.val a =
          some (bdPerm pre • R, .stopped (bdPerm pre • p₀)) := by
        rw [hfx, hx]; rfl
      have hσ' : σ'.th.val a = some (bdPerm pre • R, .stopped (bdPerm pre • p₀)) := by
        rw [hTbl.th a, ite_eq_left (FMap.mem_dom_of_eq_some hρ),
          ite_eq_left (Or.inr (FMap.mem_dom_of_eq_some ha)), hρ]
      have hRR : bdPerm pre • R = R := by
        have h1 := hF'.agree.hdls a
        rw [hσ', hz'h R hpa] at h1
        exact (Excl.mk.inj (Option.some.inj h1)).symm
      rw [hRR] at hσ'
      have hp₀ : bdPerm pre • p₀ = emp := hQ _ (hF'.good.stopped a _ _ hσ')
      refine ⟨Or.inr ⟨⟨a, rfl⟩, R, _, _, ha, hσ', hp₀⟩, fun _ => ?_⟩
      rw [hx]
      show p₀ = emp
      rw [← inv_smul_smul (bdPerm pre) p₀, hp₀, NomSepAlg.smul_emp]
    · have hρ : (bdPerm pre • x.pool).th.val a = none := by
        rw [hfx, FMap.val_eq_none hnd]; rfl
      refine ⟨Or.inl ?_, fun h => absurd h hnd⟩
      rw [hTbl.th a, ite_eq_right (FMap.not_mem_dom_iff.2 hρ)]
      refine ite_eq_right fun h => ?_
      rcases h with h | h
      · exact hnin h
      · obtain ⟨hh, hhv⟩ := FMap.mem_dom_iff.1 h
        obtain ⟨e', he'⟩ := hdl_sub' hI.park_sub hhv
        obtain ⟨w, hw⟩ := thr_env_join hfit ht
        have h1 := FMap.join_iff.1 (part_join_iff.1 hw).2.1 a
        have hg2 : g.2.1 = (LzSt.shown x).2.1 := congrArg (fun q => q.1) hsh
        rw [hpa, hg2, LzSt.shown_hdl x hpriv, he'] at h1
        exact hdl_clash h1

private theorem _root_.SSA.Pool.TAct.gv_disj {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {Pc Po : Finset 𝔸} (h : TAct sem T p l T' p') (hmade : l.made = ∅) (hpl : l.plain)
    (hlkC : ∀ R e, T.lk.val (Lbl.ent l) = some (R, e) →
      Disjoint (tkn e.part) (Pc ∪ Po) ∧ ∀ q ∈ sem R, Disjoint (tkn q) Pc)
    (hthC : ∀ R e, T.th.val (Lbl.ent l) = some (R, e) → Disjoint (tkn e.part) (Pc ∪ Po))
    (hp : Disjoint (tkn p) Po) : Disjoint (tkn (Lbl.gv l)) (Po ∪ Pc) := by
  rw [Finset.union_comm]
  cases h with
  | fork => simp [Lbl.made] at hmade
  | newlock => simp [Lbl.made] at hmade
  | stop => exact hpl.elim
  | join a R pq hj ha =>
    simp only [Lbl.ent, Lbl.gv] at hthC ⊢
    exact hthC R (.stopped pq) ha
  | detach =>
    show Disjoint (tkn (emp : Part 𝔸 W Fml)) _
    rw [part_emp]
    simp [tkn]
  | acquire ℓ cl r hh hj hl =>
    simp only [Lbl.ent, Lbl.gv] at hlkC ⊢
    exact (hlkC _ (.free r) hl).1
  | destroy ℓ R r hj hl =>
    simp only [Lbl.ent, Lbl.gv] at hlkC ⊢
    exact (hlkC _ (.free r) hl).1
  | release ℓ cl pR hh hj hl hpR hj₀ =>
    simp only [Lbl.ent, Lbl.gv] at hlkC ⊢
    exact Finset.disjoint_union_right.2 ⟨(hlkC _ .held hl).2 pR hpR,
      Finset.disjoint_of_subset_left ((tkn_subset_of_join hj₀).trans
        (tkn_subset_of_join hj)) hp⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.NodeOf.made_learnt {X : Type u} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N D : Finset 𝔸} {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    (hn : NodeOf c l B N c') (h : TAct sem T p l T' p') (hmade : l.made = ∅)
    (hT : Supports (↑D : Set 𝔸) T) : B = ∅ ∧ N ⊆ D := by
  cases hn with
  | join =>
    cases h with
    | join a R pq hj ha => exact ⟨rfl, ThrE.supp_of_stopped (Tbl.supports_th hT ha).2.2⟩
  | detach => exact ⟨rfl, Finset.empty_subset _⟩
  | newlock => simp [Lbl.made] at hmade
  | acquire =>
    cases h with
    | acquire ℓ cl r hh hj hl => exact ⟨rfl, LockE.supp_of_free (Tbl.supports_lk hT hl).2.2⟩
  | release => exact ⟨rfl, Finset.empty_subset _⟩
  | destroy =>
    cases h with
    | destroy ℓ R r hj hl => exact ⟨rfl, LockE.supp_of_free (Tbl.supports_lk hT hl).2.2⟩

theorem proof_back_step_tact_out (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Z} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hn : NodeOf c l B N c')
    (hact : TAct sem σ.toTbl p l T' p') (hσ₁ : σ₁ = (σ.withTbl T').setThr t c' p')
    (hmade : l.made = ∅) (hnin : (Lbl.ent l) ∉ gh.Pc) :
    BackStepAt M sem E fz own G Rs F bs gh D σ q z t B N σ₁ := by
  intro D' σ' x' hB hIA hK hsh hfit _hst _hd _hsafe hout _hout₁ _hPr _hIA₁
  subst hσ₁
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hHeap, hD', z', hF'⟩ := hB
  have hI : BackInv sem own G gh D σ (lzOf q) ((SSA.SC.Pool.Env.liberal M sem E F).part (lzOf q).env)
      (E.part (lzOf q).env.env) := hIA
  have hsh' : ((Env.lazyOf M sem E G Rs F).part q).2 = (LzSt.shown (lzOf q)).2 := hsh
  set g := (Env.lazyOf M sem E G Rs F).part q with hgdef
  set n := (Lbl.ent l) with hndef
  -- the source
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hnT : n ∈ σ.lk.dom ∪ σ.th.dom := (TAct.ent_mem hact) hmade
  have hpl : l.plain := hn.plain
  have hpriv : n ∉ (lzOf q).priv := fun h => Finset.disjoint_left.1 hI.privApart h hnT
  have hnop : n ∉ (lzOf q).env.priv := fun h => Finset.disjoint_left.1 hI.libPrivApart h hnT
  have hnP : n ∉ x'.priv := by
    rw [hLib.priv, Finset.mem_union, not_or]; exact ⟨hnop, hnin⟩
  have hgv : Disjoint (tkn (Lbl.gv l)) x'.priv := by
    rw [hLib.priv]
    exact hact.gv_disj hmade hpl (fun R e h => hI.tsLkOut n hnin R e h)
      (fun R e h => hI.tsThOut n hnin R e h) (hI.tsOld t c p ht)
  obtain ⟨rfl, hND⟩ := hn.made_learnt hact hmade (Cfg.supports_tbl hK.pool)
  have hzD : supp z.1 ⊆ D := Known.supp_whole hK hfit
  have hD1 : D ∪ N ∪ supp z.1 = D := by
    rw [Finset.union_eq_left.2 hND, Finset.union_eq_left.2 hzD]
  have hTe := (TAct.tbl_eq hact)
  have hgh : gh.made ((((σ.withTbl T').setThr t c' p').lk.dom ∪
      ((σ.withTbl T').setThr t c' p').th.dom) \ (σ.lk.dom ∪ σ.th.dom)) = gh := by
    have : ((((σ.withTbl T').setThr t c' p').lk.dom ∪
        ((σ.withTbl T').setThr t c' p').th.dom) \ (σ.lk.dom ∪ σ.th.dom)) = ∅ := by
      refine Finset.sdiff_eq_empty_iff_subset.2 fun m hm => ?_
      by_cases hmn : m = n
      · exact hmn ▸ hnT
      rcases Finset.mem_union.1 hm with hm | hm
      · refine Finset.mem_union_left _ ?_
        obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hm
        exact FMap.mem_dom_of_eq_some ((hTe.1 m fun h => hmn h.1).symm.trans hv)
      · refine Finset.mem_union_right _ ?_
        obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hm
        exact FMap.mem_dom_of_eq_some ((hTe.2 m fun h => hmn h.1).symm.trans hv)
    rw [this, BkGh.made_empty]
  rw [hD1, hgh]
  -- the names of the source
  have hDq : Supports (X := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (↑D : Set 𝔸) (lzOf q) :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
  obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hDq
  obtain ⟨hDopool, -, hDoenv, hDofree, -⟩ := LibSt.supports_iff.1 hDenv
  -- the thread in the target, and the product of the other slots
  set f : Z → Tree (thrSigF 𝔸 Fml S).R Y := fun z => Tree.ret (fz z) with hfdef
  have ht₂ : x'.pool.pool.val t = some (Tree.bind c f, p) := by
    rw [hLib.pool, FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hI.libThr h htm, ht]
    rfl
  have htm₂ : t ∈ x'.pool.pool.dom := FMap.mem_dom_of_eq_some ht₂
  obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hLib.prod ht₂
  set P := x'.priv with hPdef
  have hgS : Join (stripTok P p) (stripTok P R) ((SSA.SC.Pool.Env.liberal M sem E F).part x') :=
    stripTok_join (P := P) hpR
  have hSA := (TAct.strip hact) hnP hgv
  -- the entry of the target at `n`
  have hz'h : ∀ Rf : Fml, p.2.1.val n = some ⟨Rf⟩ → z'.2.1.val n = some ⟨Rf⟩ := by
    intro Rf hRf
    have h1 : (stripTok P p).2.1.val n = some ⟨Rf⟩ := by
      show (if n ∈ P then none else p.2.1.val n) = _
      rw [ite_eq_right hnP, hRf]
    obtain ⟨Rest, -, hRest⟩ := Cfg.take_env hF'.prod
    exact hdl_sub (Sub.trans (Sub.of_join_right (join_hdl_erase h1))
      (Sub.trans (Sub.of_join_left hgS) (Sub.of_join_left hRest)))
  have hlk2 : (Lbl.isLk l) = true → σ'.toTbl.lk.val n = σ.toTbl.lk.val n := by
    intro hlk
    obtain ⟨hown, hpark⟩ := back_ent_lk hI hP hfit hsh' ht hact hlk hmade
    rw [← hndef] at hown hpark
    show σ'.lk.val n = σ.lk.val n
    rw [hTbl.lk n]
    rcases hown with h | ⟨e, h, hh⟩
    · rw [h]; simp [hnin, hpark]
    · rw [h]; simp only [hh]; exact ite_eq_right fun h' => by simp at h'; exact hpriv h'
  have hth2 := fun hlk => back_ent_th hI hP hfit hsh' ht hact hlk hmade hpl hnin hTbl hF' hz'h
  obtain ⟨T₂', hTA2, hT2lk, hT2th⟩ := TAct.retable hSA (T₂ := σ'.toTbl) hlk2 (fun hlk => (hth2 hlk).1)
  -- the move of the target
  obtain ⟨gS₁, z'', hgS₁, hF''⟩ := TAct.fit_frame (Tree.bind c f) hF' hgS hTA2 hpl
  have hTAg := hTA2.frame hgS hgS₁
  obtain ⟨g₁', hg₁', hsg₁⟩ := unstrip_join (X := x'.prod) hgS₁ fun m hm => by
    have hte := TAct.tokEq hact (m := m) (fun e => hnP (hndef ▸ e ▸ hm))
      (fun h => Finset.disjoint_left.1 hgv h hm)
    rw [hte.1, hte.2.1, hte.2.2]
    exact ⟨hpR.2.1 m, hpR.2.2.1 m, hpR.2.2.2 m⟩
  -- the state of the liberal environment after the move
  have hgE : E.part x'.env = E.part (lzOf q).env.env := congrArg E.part hLib.env
  have hsl₂ : (x'.pool.setThr t (Tree.bind c' f) p').slots = x'.pool.slots := by
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 htm₂)]
  have hprod₂ : BigJoin ((x'.pool.setThr t (Tree.bind c' f) p').part (E.part (lzOf q).env.env))
      (x'.pool.setThr t (Tree.bind c' f) p').slots g₁' := by
    rw [Cfg.part_setThr, hsl₂]
    exact BigJoin.replace (Cfg.thr_mem_slots.2 htm₂) hR hg₁'
  have hDσ₂ : Supports (↑D : Set 𝔸) x'.pool :=
    BackLib.supports_pool H.fzEq hLib hDopool hK.pool hI.pcD
  have hDqE : Supports (↑D : Set 𝔸) x'.env := by
    rw [hLib.env]
    exact hDoenv
  have hlb : LbThr M sem E x' (∅ \ x'.free) N (.node l)
      ⟨x'.pool.setThr t (Tree.bind c' f) p', g₁', x'.env, x'.free \ ∅, x'.priv⟩ :=
    LbThr.out (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv)
      (BStep.node ht₂ (NodeOf.bind hn f) hact) hmade ⟨D, hDσ₂, hDqE, by simp⟩
      (by rw [hgE]; exact hprod₂)
  have hpx : (SSA.SC.Pool.Env.liberal M sem E F).part
      ⟨x'.pool.setThr t (Tree.bind c' f) p', g₁', x'.env, x'.free \ ∅, x'.priv⟩ = gS₁ := hsg₁
  have hmv : ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc
      (D' ∪ N ∪ supp z'.1, σ'.withTbl T₂',
        ⟨x'.pool.setThr t (Tree.bind c' f) p', g₁', x'.env, x'.free \ ∅, x'.priv⟩) := fun acc hacc =>
    EMove.mk hF' (Or.inl ⟨hlb, hacc⟩)
      (by
        rw [hpx]
        exact Move.node (EAct.node hpl hTAg)
          (by rw [hn.new_eq]; exact Finset.disjoint_empty_left _))
      ⟨z'', by rw [hpx]; exact hF''⟩ (by simp)
  refine ⟨_, _, _, ?_, hmv⟩
  refine ⟨pre, hbs, hP, ?_, ?_, ?_, hHeap, ?_, z'', by rw [hpx]; exact hF''⟩
  · -- the pool of the target
    refine ⟨hPool.pool, hPool.tok, hPool.out, ?_⟩
    obtain ⟨r₀, ph, h1, h2, h3⟩ := hPool.rest
    refine ⟨r₀, ph, h1, ?_, h3⟩
    have hdm : ∀ a, a ≠ n → (a ∈ ((σ.withTbl T').setThr t c' p').th.dom ↔ a ∈ σ.th.dom) :=
      fun a ha => by
        have e : ((σ.withTbl T').setThr t c' p').th.val a = σ.th.val a := hTe.2 a fun h => ha h.1
        rw [FMap.mem_dom_iff, FMap.mem_dom_iff, e]
    by_cases hlk : (Lbl.isLk l) = true
    · convert h2 using 1
      refine Finset.filter_congr fun a _ => ?_
      have e : ((σ.withTbl T').setThr t c' p').th.val a = σ.th.val a :=
        hTe.2 a fun h => by rw [hlk] at h; exact absurd h.2 (by simp)
      rw [FMap.mem_dom_iff, FMap.mem_dom_iff, e]
    · have hlk' : (Lbl.isLk l) = false := by simpa using hlk
      have h0 : T'.th.val n = none := (TAct.th_ent_none hact) hlk' hmade hpl
      have hn0 : n ∉ ((σ.withTbl T').setThr t c' p').th.dom := FMap.not_mem_dom_iff.2 h0
      have hnσ : n ∈ σ.th.dom := (TAct.th_ent_mem hact) hlk' hmade hpl
      by_cases hnd : n ∈ (lzOf q).pool.th.dom
      · have h2' := BigJoin.insert (fun h => (Finset.mem_filter.1 h).2.2 hnσ) h2
          (show Join (((lzOf q).pool.th.val n).map (fun e => e.2.part) |>.getD emp) ph ph by
            exact (congrArg (fun v => Join v ph ph) ((hth2 hlk').2 hnd)).mpr
              (join_comm (join_emp ph)))
        convert h2' using 1
        ext a
        by_cases ha : a = n
        · rw [ha]
          simp only [Finset.mem_filter, Finset.mem_insert, true_or, iff_true]
          exact ⟨hnd, hpriv, hn0⟩
        · simp only [Finset.mem_filter, Finset.mem_insert, ha, false_or, hdm a ha]
      · convert h2 using 1
        refine Finset.filter_congr fun a ha' => ?_
        have ha : a ≠ n := fun h => hnd (h ▸ ha')
        rw [hdm a ha]
  · -- the table of the target
    refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · show T₂'.lk.val ℓ = _
      rw [hT2lk ℓ]
      by_cases hc : ℓ = n ∧ (Lbl.isLk l) = true
      · rw [ite_eq_left hc, hc.1]
        obtain ⟨hown, hpark⟩ := back_ent_lk hI hP hfit hsh' ht hact hc.2 hmade
        rw [← hndef] at hown hpark
        rcases hown with h | ⟨e, h, hh⟩
        · rw [h]; simp [hnin, hpark]; rfl
        · rw [h]; simp only [hh]
          rw [ite_eq_right fun h' => by simp at h'; exact hpriv h']
          rfl
      · rw [ite_eq_right hc]
        have e : ((σ.withTbl T').setThr t c' p').lk.val ℓ = σ.lk.val ℓ :=
          hTe.1 ℓ fun h => hc ⟨h.1, h.2⟩
        rw [e]
        exact hTbl.lk ℓ
    · show T₂'.th.val a = _
      rw [hT2th a]
      by_cases hc : a = n ∧ (Lbl.isLk l) = false
      · rw [ite_eq_left hc, hc.1]
        have h0 : T'.th.val n = none := (TAct.th_ent_none hact) hc.2 hmade hpl
        have hn0 : n ∉ ((σ.withTbl T').setThr t c' p').th.dom := FMap.not_mem_dom_iff.2 h0
        rw [h0]
        split_ifs with hA hB hD
        · exact absurd hB fun h => h.elim hpriv hn0
        · rfl
        · rfl
        · exact h0.symm
      · rw [ite_eq_right hc]
        have e1 : ((σ.withTbl T').setThr t c' p').th.val a = σ.th.val a :=
          hTe.2 a fun h => hc ⟨h.1, h.2⟩
        have e2 : a ∈ ((σ.withTbl T').setThr t c' p').th.dom ↔ a ∈ σ.th.dom := by
          rw [FMap.mem_dom_iff, FMap.mem_dom_iff, e1]
        rw [hTbl.th a]
        simp only [e1, e2]
  · -- the liberal environment after the move
    refine ⟨fun a => ?_, hLib.tok, hLib.out, hLib.rest, fun ℓ => ?_, fun a => ?_, hprod₂, hLib.env,
      by rw [Finset.sdiff_empty]; exact hLib.free, hLib.priv⟩
    · by_cases ha : a = t
      · subst ha
        simp only [Cfg.setThr, FMap.val_insert_self,
          FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hI.libThr h htm]
        rfl
      · simp only [Cfg.setThr, Cfg.withTbl, FMap.val_insert_of_ne _ ha]
        exact hLib.pool a
    · show x'.pool.lk.val ℓ = _
      rw [hLib.lk ℓ]
      by_cases hℓ : ℓ ∈ gh.Pc
      · rw [ite_eq_left hℓ, ite_eq_left hℓ]
        exact (hTe.1 ℓ fun h => hnin (hndef ▸ h.1 ▸ hℓ)).symm
      · rw [ite_eq_right hℓ, ite_eq_right hℓ]
    · show x'.pool.th.val a = _
      rw [hLib.th a]
      by_cases ha : a ∈ gh.Pc
      · rw [ite_eq_left ha, ite_eq_left ha]
        exact (hTe.2 a fun h => hnin (hndef ▸ h.1 ▸ ha)).symm
      · rw [ite_eq_right ha, ite_eq_right ha]
  · -- the names known in the target
    obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
    have hhe := back_heap_eq hP hPool hTbl hLib hI hout hcc hF'.prod
    have hz'U : supp z'.1 ⊆ D ∪ (pre.map Prod.snd).toFinset := by
      rw [H.w1 _ _ _ hhe]
      refine Finset.union_subset ?_ ?_
      · have h1 := H.w1 _ _ _ hgcc.1
        exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
          Finset.subset_union_left
      · intro a ha
        have hc := supp_fst_subset_part hI.seenProd (mem_supp_smul.1 ha)
        have hcD : (bdPerm pre)⁻¹ a ∈ D := hI.seenD hDq hc
        have e1 : a = bdPerm pre ((bdPerm pre)⁻¹ a) := by simp
        rcases bdPerm_mem pre ((bdPerm pre)⁻¹ a) with h | h | h
        · rw [e1, h]
          exact Finset.mem_union_left _ hcD
        · rw [e1]
          refine Finset.mem_union_left _ (hDwait ?_)
          simp only [List.mem_toFinset, List.mem_map] at h
          obtain ⟨b, hb, hb'⟩ := h
          rw [← hb']
          exact hP.wait b hb
        · rw [e1]
          exact Finset.mem_union_right _ h
    have hUbs : (pre.map Prod.snd).toFinset ⊆ (bs.map Prod.snd).toFinset := by
      rw [hbs, List.map_append, List.toFinset_append]
      exact Finset.subset_union_left
    refine Finset.union_subset (Finset.union_subset hD' ?_) ?_
    · exact hND.trans Finset.subset_union_left
    · exact hz'U.trans (Finset.union_subset_union subset_rfl hUbs)

end

end SSA.Ve2a996fe.SC.Pool
