module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackShared.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStepStop.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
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

private theorem back_step_stop_x (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hstop : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (hpriv' : Disjoint x.env.priv σ.pool.dom)
    (hT' : LzBackT M sem E F fz bs gh D σ g x D' σ' x')
    (hI : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hDq : Supports (↑D : Set 𝔸) x) (hg2' : g.2 = x.shown.2) (hzD : supp z.1 ⊆ D)
    (hfit : FitsAt sem σ g z) (hst : Step M sem σ g t B N σ₁) (hout : σ.out = FMap.empty)
    (hDσ : Supports (↑D : Set 𝔸) σ) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs (gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) σ₁ g x D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'') := by
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hHeap, hD', z', hF'⟩ := hT'
  obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hDq
  obtain ⟨hDopool, -, hDoenv, -, -⟩ := LibSt.supports_iff.1 hDenv
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some hstop
  have htx : t ∉ x.priv := fun h => Finset.disjoint_left.1 hI.privThr h htm
  have hto : x.env.pool.pool.val t = none :=
    FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hI.libThr h htm
  have hx'p : x'.pool.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩
      (fun r => Tree.bind (κ r) fun z => Tree.ret (fz z)), p) := by
    rw [hLib.pool, hto, hstop]
    simp [Tree.bind_node]
  have hprod' : BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod := by
    rw [hLib.env]; exact hLib.prod
  have hna' : ∀ (k : S.Kind) (v : S.Arg k)
      (κ₂ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p₂ : Part 𝔸 W Fml),
      x'.pool.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ₂, p₂) := by
    intro k v κ₂ p₂ h
    rw [hx'p] at h
    have := congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    simp at this
  have hnew : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x'.pool ∧
      Supports (↑s₀ : Set 𝔸) x'.env ∧
      Disjoint ((∅ : Finset 𝔸) ∩ x'.free) s₀ :=
    ⟨D, BackLib.supports_pool H.fzEq hLib hDopool hDσ hI.pcD,
      by rw [hLib.env]; exact hDoenv, by simp⟩
  have hna : ∀ {a' : (thrSigF 𝔸 Fml S).Act}
      {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Z} {p' : Part 𝔸 W Fml},
      σ.pool.val t = some (Tree.node a' κ', p') → a'.kind = Sum.inr .stop := by
    intro a' κ' p' h
    rw [hstop] at h
    exact (congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)).symm
  -- the names of the whole of the target: those known, and those that are bound later
  obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
  have hhe := back_heap_eq hP hPool hTbl hLib hI hout hcc hF'.prod
  have hz'U : supp z'.1 ⊆ D ∪ (pre.map Prod.snd).toFinset := by
    rw [H.w1 _ _ _ hhe]
    refine Finset.union_subset ?_ ?_
    · have h1 := H.w1 _ _ _ hgcc.1
      exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
        Finset.subset_union_left
    · intro n hn
      have hc := supp_fst_subset_part hI.seenProd (mem_supp_smul.1 hn)
      have hcD : (bdPerm pre)⁻¹ n ∈ D := hI.seenD hDq hc
      have e1 : n = bdPerm pre ((bdPerm pre)⁻¹ n) := by simp
      rcases bdPerm_mem pre ((bdPerm pre)⁻¹ n) with h | h | h
      · rw [e1, h]
        exact Finset.mem_union_left _ hcD
      · rw [e1]
        refine Finset.mem_union_left _ (hDwait ?_)
        simp only [List.mem_toFinset, List.mem_map] at h
        obtain ⟨c, hc, hc'⟩ := h
        rw [← hc']
        exact hP.wait c hc
      · rw [e1]
        exact Finset.mem_union_right _ h
  have hUbs : (pre.map Prod.snd).toFinset ⊆ (bs.map Prod.snd).toFinset := by
    rw [hbs, List.map_append, List.toFinset_append]
    exact Finset.subset_union_left
  have hDD : D' ∪ ∅ ∪ supp z'.1 ⊆ D ∪ (bs.map Prod.snd).toFinset :=
    Finset.union_subset (Finset.union_subset hD' (Finset.empty_subset _))
      (hz'U.trans (Finset.union_subset_union subset_rfl hUbs))
  cases hst with
  | @stop κ' p' Q ht htok hth hpQ =>
    obtain rfl : p = p' := by
      rw [hstop] at ht
      exact (Prod.mk.inj (Option.some.inj ht)).2
    have htth : t ∈ σ.th.dom := FMap.mem_dom_of_eq_some hth
    have hdom1 : (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).th.dom =
        σ.th.dom := by
      show (σ.th.insert t (Q, .stopped p)).dom = σ.th.dom
      rw [FMap.dom_insert, Finset.insert_eq_of_mem htth]
    have hlk1 : (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).lk.dom =
        σ.lk.dom := rfl
    have hσ1 : ∀ a, a ≠ t →
        (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).th.val a =
          σ.th.val a := fun a h => FMap.val_insert_of_ne _ h _
    have hσ1t : (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).th.val t =
        some (Q, .stopped p) := FMap.val_insert_self _ _ _
    rw [hlk1, hdom1, Finset.sdiff_self, BkGh.made_empty, union_emp_supp_eq hzD]
    have htoe : t ∉ x.env.priv := fun h =>
      Finset.disjoint_left.1 hI.libPrivApart h (Finset.mem_union_right _ htth)
    have htold : x.env.pool.tok.val t = none :=
      old_tok_none hfit hg2' hI.prodOk hI.libProd htok htoe htx
    have hx'tok : x'.pool.tok.val t = some Q := by
      rw [hLib.tok, htold]
      exact htok
    by_cases hPc : t ∈ gh.Pc
    · -- a thread of `Pc`: a step in the own table of the liberal environment
      have hx'th : x'.pool.th.val t = some (Q, .running) := by
        rw [hLib.th, ite_eq_left hPc]
        exact hth
      have hprodC := Cfg.prod_stop_own hprod' hx'p hx'th hx'tok
      have hstep' : Step M sem x'.pool (E.part x'.env) t ∅ ∅
          (((x'.pool.withTbl (x'.pool.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t) :=
        Step.stop hx'p hx'tok hx'th hpQ
      have hlb : LbThr M sem E x' (∅ \ x'.free) ∅ .quiet
          ⟨((x'.pool.withTbl (x'.pool.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
            x'.priv ∪ ∅⟩ :=
        LbThr.own (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv) hstep' hna'
          hnew hprodC
      have htP : t ∈ x'.priv := by
        rw [hLib.priv]
        exact Finset.mem_union_right _ hPc
      have hpart : stripTok (x'.priv ∪ ∅)
          ((x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t) : Part 𝔸 W Fml) =
          stripTok x'.priv x'.prod := by
        rw [Finset.union_empty]
        exact stripTok_erase_run htP x'.prod
      have hfits : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part
          ⟨((x'.pool.withTbl (x'.pool.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
            x'.priv ∪ ∅⟩) := by
        show Fits sem σ' (stripTok _ _)
        rw [hpart]
        exact ⟨z', hF'⟩
      have hmv : ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc
          (D' ∪ ∅ ∪ supp z'.1, σ',
            ⟨((x'.pool.withTbl (x'.pool.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t,
              (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
              x'.priv ∪ ∅⟩) := fun acc hacc =>
        EMove.mk hF' (Or.inl ⟨hlb, hacc⟩)
          (Move.quiet (congrArg Prod.snd hpart)) hfits (by simp)
      refine ⟨_, _, _, ?_, hmv⟩
      refine ⟨pre, hbs, hP,
        ⟨hPool.pool, hPool.tok, hPool.out, by rw [hdom1]; exact hPool.rest⟩, ⟨hTbl.lk, ?_⟩, ?_,
        hHeap, hDD, hfits⟩
      · intro a
        rw [hTbl.th a, hdom1]
        by_cases hat : a = t
        · subst hat
          by_cases h1 : a ∈ (bdPerm pre • x.pool).th.dom
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (Or.inl hPc), ite_eq_left (Or.inl hPc)]
        · rw [hσ1 a hat]
      · refine ⟨orElse_erase_map hLib.pool hto, orElse_erase hLib.tok htold, hLib.out, hLib.rest,
          hLib.lk, ?_, ?_, hLib.env, by simpa only [Finset.sdiff_empty] using hLib.free,
          by rw [Finset.union_empty]; exact hLib.priv⟩
        · intro a
          by_cases hat : a = t
          · subst hat
            rw [ite_eq_left hPc, hσ1t]
            exact FMap.val_insert_self _ _ _
          · rw [hσ1 a hat]
            show (x'.pool.th.insert t _).val a = _
            rw [FMap.val_insert_of_ne _ hat]
            exact hLib.th a
        · rw [← hLib.env]
          exact hprodC
    · -- a thread outside `Pc`: a move by `out`, and the label on the table of the target
      have hpark : t ∉ x.park.2.1.dom := fun h => (hI.deadThr t h).1 htm
      have hnot : t ∉ (bdPerm pre • x.pool).th.dom := by
        intro h
        have h' : t ∈ x.pool.th.dom.map (bdPerm pre).toEmbedding := h
        obtain ⟨n, hn, hnt⟩ := Finset.mem_map.1 h'
        have hs : Supports (↑x.seen : Set 𝔸) x.pool.th := fun π hπ =>
          congrArg (fun c : Cfg 𝔸 S W Fml Y => c.th) (hI.seenPool π hπ)
        have hfix : bdPerm pre n = n := hP.fix (FMap.dom_subset_of_supports hs hn)
          (fun hw => Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_right _ hn) hw)
        have hnt' : n = t := hfix.symm.trans hnt
        subst hnt'
        by_cases hp' : n ∈ x.priv
        · exact htx hp'
        · exact (hI.cpTh n hn hp').1 htm
      have hσ'th : σ'.th.val t = some (Q, .running) := by
        rw [hTbl.th t, ite_eq_right hnot, ite_eq_right (not_or.2 ⟨hPc, hpark⟩)]
        exact hth
      have htP : t ∉ x'.priv := by
        rw [hLib.priv]
        exact fun h => (Finset.mem_union.1 h).elim htoe hPc
      have hpP : Disjoint (tkn p) x'.priv := by
        rw [hLib.priv]
        refine Finset.disjoint_union_right.2 ⟨hI.tsOld t _ p hstop, ?_⟩
        exact Finset.disjoint_of_subset_left
          ((tkn_subset_supp_snd p).trans (H.tokNamed Q p hpQ)) (hI.tokOut t hPc Q htok)
      obtain ⟨Eg, hpE, hEr, hprodC⟩ := Cfg.prod_stop_out hprod' hx'p hx'tok
      have hbs₂ := BStep.stop (M := M) (sem := sem) hx'p hx'tok hpQ
      have hlb : LbThr M sem E x' (∅ \ x'.free) ∅ (.node (.stop t p))
          ⟨(x'.pool.dropThr t).dropTok t, (Eg.1, Eg.2.1, Eg.2.2.1, Eg.2.2.2.erase t), x'.env,
            x'.free \ ∅, x'.priv⟩ :=
        LbThr.out (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv) hbs₂ rfl
          hnew hprodC
      obtain ⟨m, hm1, hm2⟩ := join_assoc' hpE hEr
      have h1 : Join (stripTok x'.priv m) (runTok W t Q) (stripTok x'.priv x'.prod) := by
        have := stripTok_join (P := x'.priv) hm2
        rwa [stripTok_runTok htP] at this
      have h2 : Join p (stripTok x'.priv ((Eg.1, Eg.2.1, Eg.2.2.1, Eg.2.2.2.erase t) : Part 𝔸 W Fml))
          (stripTok x'.priv m) := by
        have := stripTok_join (P := x'.priv) hm1
        rwa [stripTok_eq_of_disjoint hpP] at this
      have hact : EAct sem σ'.toTbl (stripTok x'.priv x'.prod) (.stop t p)
          (σ'.toTbl.thIns t (Q, .stopped p))
          (stripTok x'.priv ((Eg.1, Eg.2.1, Eg.2.2.1, Eg.2.2.2.erase t) : Part 𝔸 W Fml)) :=
        EAct.stop t Q p h1 hσ'th (TAct.stop t Q p hσ'th hpQ h2)
      have hfits := fits_stop_tgt hF' hσ'th hpQ h1 h2
      have hmv : ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc
          (D' ∪ ∅ ∪ supp z'.1, σ'.withTbl (σ'.toTbl.thIns t (Q, .stopped p)),
            ⟨(x'.pool.dropThr t).dropTok t, (Eg.1, Eg.2.1, Eg.2.2.1, Eg.2.2.2.erase t), x'.env,
              x'.free \ ∅, x'.priv⟩) := fun acc hacc =>
        EMove.mk hF' (Or.inl ⟨hlb, hacc⟩)
          (Move.node hact (Finset.disjoint_empty_left _)) hfits (by simp)
      refine ⟨_, _, _, ?_, hmv⟩
      refine ⟨pre, hbs, hP,
        ⟨hPool.pool, hPool.tok, hPool.out, by rw [hdom1]; exact hPool.rest⟩, ⟨hTbl.lk, ?_⟩, ?_,
        hHeap, hDD, hfits⟩
      · intro a
        rw [hdom1]
        by_cases hat : a = t
        · subst hat
          show (σ'.th.insert a _).val a = _
          rw [FMap.val_insert_self, ite_eq_right hnot, ite_eq_right (not_or.2 ⟨hPc, hpark⟩), hσ1t]
        · show (σ'.th.insert t _).val a = _
          rw [FMap.val_insert_of_ne _ hat, hTbl.th a, hσ1 a hat]
      · refine ⟨orElse_erase_map hLib.pool hto, orElse_erase hLib.tok htold, hLib.out, hLib.rest,
          hLib.lk, ?_, ?_, hLib.env, by simpa only [Finset.sdiff_empty] using hLib.free,
          hLib.priv⟩
        · intro a
          show x'.pool.th.val a = _
          rw [hLib.th a]
          by_cases hat : a = t
          · subst hat
            rw [ite_eq_right hPc, ite_eq_right hPc]
          · rw [hσ1 a hat]
        · rw [← hLib.env]
          exact hprodC
  | @stopRest κ' p' r' Q ht htok hpQ hth hr =>
    obtain rfl : p = p' := by
      rw [hstop] at ht
      exact (Prod.mk.inj (Option.some.inj ht)).2
    have e1 : (((σ.dropThr t).setRest r').dropTok t).lk.dom ∪
        (((σ.dropThr t).setRest r').dropTok t).th.dom = σ.lk.dom ∪ σ.th.dom := rfl
    rw [e1, Finset.sdiff_self, BkGh.made_empty, union_emp_supp_eq hzD]
    have htoe : t ∉ x.env.priv := by
      by_cases hPc : t ∈ gh.Pc
      · exact fun h => Finset.disjoint_left.1 hI.pcApart hPc (Finset.mem_union_right _ h)
      · exact fun h => Finset.disjoint_left.1 hpriv' h htm
    have htold : x.env.pool.tok.val t = none :=
      old_tok_none hfit hg2' hI.prodOk hI.libProd htok htoe htx
    have hx'tok : x'.pool.tok.val t = some Q := by
      rw [hLib.tok, htold]
      exact htok
    obtain ⟨r'', hr'', hprodC⟩ := Cfg.prod_stopRest hprod' hx'p hx'tok
    have hrest : Join x.env.pool.rest r' r'' := by
      obtain ⟨bc, hbc, hobc⟩ := join_assoc hLib.rest (join_comm hr'')
      obtain rfl := join_func hbc (join_comm hr)
      exact hobc
    have hxz : x'.prod.2.2.2.val t = some ⟨Q⟩ := Cfg.tok_whole hprod' hx'tok
    by_cases hPc : t ∈ gh.Pc
    · -- a thread of `Pc`: a step in the own table of the liberal environment
      have hx'th : x'.pool.th.val t = none := by
        rw [hLib.th, ite_eq_left hPc]
        exact hth
      have hstep' : Step M sem x'.pool (E.part x'.env) t ∅ ∅
          (((x'.pool.dropThr t).setRest r'').dropTok t) :=
        Step.stopRest hx'p hx'tok hpQ hx'th hr''
      have hlb : LbThr M sem E x' (∅ \ x'.free) ∅ .quiet
          ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
            x'.priv ∪ ∅⟩ :=
        LbThr.own (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv) hstep' hna'
          hnew hprodC
      have htP : t ∈ x'.priv := by
        rw [hLib.priv]
        exact Finset.mem_union_right _ hPc
      have hpart : stripTok (x'.priv ∪ ∅)
          ((x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t) : Part 𝔸 W Fml) =
          stripTok x'.priv x'.prod := by
        rw [Finset.union_empty]
        exact stripTok_erase_run htP x'.prod
      have hfits : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part
          ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
            x'.priv ∪ ∅⟩) := by
        show Fits sem σ' (stripTok _ _)
        rw [hpart]
        exact ⟨z', hF'⟩
      have hmv : ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc
          (D' ∪ ∅ ∪ supp z'.1, σ',
            ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
              (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
              x'.priv ∪ ∅⟩) := fun acc hacc =>
        EMove.mk hF' (Or.inl ⟨hlb, hacc⟩)
          (Move.quiet (congrArg Prod.snd hpart)) hfits (by simp)
      refine ⟨_, _, _, ?_, hmv⟩
      refine ⟨pre, hbs, hP,
        ⟨hPool.pool, hPool.tok, hPool.out, hPool.rest⟩, ⟨hTbl.lk, hTbl.th⟩,
        ⟨orElse_erase_map hLib.pool hto, orElse_erase hLib.tok htold, hLib.out, hrest,
          hLib.lk, hLib.th, ?_, hLib.env, by simpa only [Finset.sdiff_empty] using hLib.free,
          by rw [Finset.union_empty]; exact hLib.priv⟩, hHeap, hDD, hfits⟩
      rw [← hLib.env]
      exact hprodC
    · -- a thread outside `Pc`: a move by `out`, and the label on the table of the target
      have hσ'th : σ'.th.val t = none := by
        rw [hTbl.th t]
        by_cases h1 : t ∈ (bdPerm pre • x.pool).th.dom
        · rw [ite_eq_left h1, ite_eq_right (not_or.2 ⟨htx, FMap.not_mem_dom_iff.2 hth⟩)]
        · rw [ite_eq_right h1]
          split_ifs
          · rfl
          · exact hth
      have htP : t ∉ x'.priv := by
        rw [hLib.priv]
        exact fun h => (Finset.mem_union.1 h).elim htoe hPc
      have hbs₂ := BStep.stopRest (M := M) (sem := sem) hx'p hx'tok hpQ hr''
      have hlb : LbThr M sem E x' (∅ \ x'.free) ∅ (.node (.stop t p))
          ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env,
            x'.free \ ∅, x'.priv⟩ :=
        LbThr.out (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv) hbs₂ rfl
          hnew hprodC
      have h1 : Join (stripTok x'.priv
          ((x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t) : Part 𝔸 W Fml))
          (runTok W t Q) (stripTok x'.priv x'.prod) := by
        have := stripTok_join (P := x'.priv) (join_runTok_erase hxz)
        rwa [stripTok_runTok htP] at this
      have hact : EAct sem σ'.toTbl (stripTok x'.priv x'.prod) (.stop t p) σ'.toTbl
          (stripTok x'.priv
            ((x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t) : Part 𝔸 W Fml)) :=
        EAct.gone t Q p h1 hσ'th hpQ
      have hfits : Fits sem (σ'.withTbl σ'.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part
          ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env,
            x'.free \ ∅, x'.priv⟩) := fits_gone_tgt hF' hσ'th h1
      have hmv : ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc
          (D' ∪ ∅ ∪ supp z'.1, σ'.withTbl σ'.toTbl,
            ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
              (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env,
              x'.free \ ∅, x'.priv⟩) := fun acc hacc =>
        EMove.mk hF' (Or.inl ⟨hlb, hacc⟩)
          (Move.node hact (Finset.disjoint_empty_left _)) hfits (by simp)
      refine ⟨_, _, _, ?_, hmv⟩
      refine ⟨pre, hbs, hP,
        ⟨hPool.pool, hPool.tok, hPool.out, hPool.rest⟩, ⟨hTbl.lk, hTbl.th⟩,
        ⟨orElse_erase_map hLib.pool hto, orElse_erase hLib.tok htold, hLib.out, hrest,
          hLib.lk, hLib.th, ?_, hLib.env, by simpa only [Finset.sdiff_empty] using hLib.free,
          hLib.priv⟩, hHeap, hDD, hfits⟩
      rw [← hLib.env]
      exact hprodC
  | base ht => exact absurd (hna ht) (by simp)
  | fork ht => exact absurd (hna ht) (by intro h; cases Sum.inr.inj h)
  | ret ht =>
    rw [hstop] at ht
    exact absurd (Prod.mk.inj (Option.some.inj ht)).1.symm (Tree.ret_ne_node _ _ _)
  | join ht => exact absurd (hna ht) (by intro h; cases Sum.inr.inj h)
  | detach ht => exact absurd (hna ht) (by intro h; cases Sum.inr.inj h)
  | newlock ht => exact absurd (hna ht) (by intro h; cases Sum.inr.inj h)
  | acquire ht => exact absurd (hna ht) (by intro h; cases Sum.inr.inj h)
  | release ht => exact absurd (hna ht) (by intro h; cases Sum.inr.inj h)
  | destroy ht => exact absurd (hna ht) (by intro h; cases Sum.inr.inj h)

theorem proof_back_step_stop (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml}
    (hstop : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    BackStepAt M sem E fz own G Rs F bs gh D σ q z t B N σ₁ := by
  intro D' σ' x' hT hInv hK hSh hfit hst _ _ hout _ _ _
  exact back_step_stop_x H hstop hInv.libPrivThr hT hInv
    (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state) hSh
    (Known.supp_whole hK hfit) hfit hst hout hK.pool

end

end SSA.V710257e1.SC.Pool
