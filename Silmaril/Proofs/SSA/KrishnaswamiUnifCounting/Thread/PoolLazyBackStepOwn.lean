module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackShared.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStepOwn.lean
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

private theorem _root_.SSA.Pool.TAct.dom_new {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hnew : ∀ m ∈ l.made, m ∉ T.lk.dom ∧ m ∉ T.th.dom) :
    (T'.lk.dom ∪ T'.th.dom) \ (T.lk.dom ∪ T.th.dom) = l.made := by
  ext m
  cases h with
  | fork a Q ha hj =>
    have := hnew a (by simp [Lbl.made])
    by_cases hm : m = a
    · subst hm; simp [Tbl.thIns, Lbl.made, this.1, this.2]
    · simp [Tbl.thIns, Lbl.made, hm]; tauto
  | stop a Q pq ha hpq hj =>
    have : a ∈ T.th.dom := FMap.mem_dom_of_eq_some ha
    by_cases hm : m = a
    · subst hm; simp [Tbl.thIns, Lbl.made, this]
    · simp [Tbl.thIns, Lbl.made, hm]; tauto
  | join a Q pq hj ha hj' => simp only [Tbl.thDel, FMap.dom_erase, Lbl.made]; simp; tauto
  | detach a Q e hj hQ ha he => simp only [Tbl.thDel, FMap.dom_erase, Lbl.made]; simp; tauto
  | newlock ℓ R pR hP hl hpR hj hj' =>
    have := hnew ℓ (by simp [Lbl.made])
    by_cases hm : m = ℓ
    · subst hm; simp [Tbl.lkIns, Lbl.made, this.1, this.2]
    · simp [Tbl.lkIns, Lbl.made, hm]; tauto
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    have : ℓ ∈ T.lk.dom := FMap.mem_dom_of_eq_some hl
    by_cases hm : m = ℓ
    · subst hm; simp [Tbl.lkIns, Lbl.made, this]
    · simp [Tbl.lkIns, Lbl.made, hm]; tauto
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    have : ℓ ∈ T.lk.dom := FMap.mem_dom_of_eq_some hl
    by_cases hm : m = ℓ
    · subst hm; simp [Tbl.lkIns, Lbl.made, this]
    · simp [Tbl.lkIns, Lbl.made, hm]; tauto
  | destroy ℓ R r hj hl hj' => simp only [Tbl.lkDel, FMap.dom_erase, Lbl.made]; simp; tauto

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem Lbl.made_subset_ent (l : SSA.Pool.Lbl 𝔸 W Fml) : l.made ⊆ {(Lbl.ent l)} := by
  cases l <;> simp [Lbl.made, Lbl.ent]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.NodeOf.made_eq {X : Type u} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') : l.made = B := by
  cases h <;> rfl

private theorem Cfg.supp_lk_free {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) σ) {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (e : σ.lk.val ℓ = some (R, .free r)) : supp r ⊆ D := by
  have h1 := FMap.supports_val (Tbl.supports_iff.1 (Cfg.supports_iff.1 h).1).1 e
  refine supp_subset fun π hπ => ?_
  have := congrArg Prod.snd (h1 π hπ)
  simp only [Prod.smul_snd, LockE.smul_free] at this
  exact LockE.free.inj this

private theorem Cfg.supp_th_stopped {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) σ) {a : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml}
    (e : σ.th.val a = some (Q, .stopped p)) : supp p ⊆ D := by
  have h1 := FMap.supports_val (Tbl.supports_iff.1 (Cfg.supports_iff.1 h).1).2 e
  refine supp_subset fun π hπ => ?_
  have := congrArg Prod.snd (h1 π hπ)
  simp only [Prod.smul_snd, ThrE.smul_stopped] at this
  exact ThrE.stopped.inj this

private theorem back_cellFree {gh : BkGh 𝔸} {D U : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {g z : Part 𝔸 W Fml} {n : 𝔸}
    (hLib : BackLib fz U gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hz : BigJoin (σ.part g) σ.slots z) (hn : n ∈ gh.Pc) (hzn : CellFree n z) :
    CellFree n x'.prod := by
  set gE := E.part x.env.env
  -- the old threads and `E` have no token at `n`
  have hxn : x.prod.2.2.1.val n = none := by
    refine FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hInv.tsEnv ?_
      (Finset.mem_union_left _ hn)
    simp [tkn, h]
  have hnp : n ∉ x.env.priv := fun h => Finset.disjoint_left.1 hInv.pcApart hn (by simp [h])
  have hon : x.env.prod.2.2.1.val n = none := by
    obtain ⟨r, -, hr⟩ := Cfg.take_env hInv.prodOk
    have hj := cells_at hr n
    have e : ((SSA.SC.Pool.Env.liberal M sem E F).part x.env).2.2.1.val n =
        x.env.prod.2.2.1.val n := by
      show (if n ∈ x.env.priv then none else x.env.prod.2.2.1.val n) = _
      rw [ite_eq_right hnp]
    rw [e, hxn] at hj
    cases h1 : x.env.prod.2.2.1.val n with
    | none => rfl
    | some c =>
      rw [h1] at hj
      cases h2 : r.2.2.1.val n with
      | none => rw [h2] at hj; exact absurd hj (by simp [OJoin])
      | some _ => rw [h2] at hj; exact hj.elim
  have hO : ∀ k ∈ x.env.pool.slots, CellFree n (x.env.pool.part gE k) := fun k hk =>
    CellFree.of_sub_none (sub_of_slot hInv.libProd hk) hon
  have hS : ∀ k ∈ σ.slots, CellFree n (σ.part g k) := fun k hk =>
    CellFree.of_sub (sub_of_slot hz hk) hzn
  refine CellFree.bigJoin hLib.prod fun k hk => ?_
  cases k with
  | thr m =>
    show CellFree n (((x'.pool.pool.val m).map Prod.snd).getD emp)
    rw [hLib.pool m]
    cases ho : x.env.pool.pool.val m with
    | some e =>
      have := hO (.thr m) (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ho))
      rwa [Cfg.part_thr_of ho] at this
    | none =>
      cases hs : σ.pool.val m with
      | none => exact CellFree.emp n
      | some e =>
        have := hS (.thr m) (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
        rw [Cfg.part_thr_of hs] at this
        simpa using this
  | tok m =>
    show CellFree n (optTok W m (x'.pool.tok.val m))
    cases x'.pool.tok.val m with
    | none => exact CellFree.emp n
    | some Q => intro c hc; exact absurd hc (by simp [runTok])
  | lock ℓ =>
    show CellFree n (((x'.pool.lk.val ℓ).map fun e => e.2.part).getD emp)
    rw [hLib.lk ℓ]
    split_ifs
    · cases hs : σ.lk.val ℓ with
      | none => exact CellFree.emp n
      | some e =>
        have := hS (.lock ℓ) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
        rwa [Cfg.part_lock_of hs] at this
    · cases ho : x.env.pool.lk.val ℓ with
      | none => exact CellFree.emp n
      | some e =>
        have := hO (.lock ℓ) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some ho))
        rwa [Cfg.part_lock_of ho] at this
  | ent a =>
    show CellFree n (((x'.pool.th.val a).map fun e => e.2.part).getD emp)
    rw [hLib.th a]
    split_ifs
    · cases hs : σ.th.val a with
      | none => exact CellFree.emp n
      | some e =>
        have := hS (.ent a) (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
        rwa [Cfg.part_ent_of hs] at this
    · cases ho : x.env.pool.th.val a with
      | none => exact CellFree.emp n
      | some e =>
        have := hO (.ent a) (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ho))
        rwa [Cfg.part_ent_of ho] at this
  | out m =>
    show CellFree n (((x'.pool.out.val m).map Prod.snd).getD emp)
    rw [hLib.out]
    cases ho : x.env.pool.out.val m with
    | none => exact CellFree.emp n
    | some e =>
      have := hO (.out m) (Cfg.out_mem_slots.2 (FMap.mem_dom_of_eq_some ho))
      rwa [Cfg.part_out_of ho] at this
  | rest =>
    exact CellFree.join hLib.rest (hO .rest Cfg.rest_mem_slots) (hS .rest Cfg.rest_mem_slots)
  | env => exact hO .env Cfg.env_mem_slots

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.NodeOf.bind_ne {X X' : Type u} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') (f : X → Tree (thrSigF 𝔸 Fml S).R X') (k : S.Kind)
    (v : S.Arg k) (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X') :
    c.bind f ≠ Tree.node ⟨.inl k, v⟩ κ := by
  intro e
  cases h <;> rw [Tree.bind_node] at e <;>
    exact absurd (congrArg (fun a => a.kind) (Tree.node_act_inj e)) (by simp)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.NodeOf.made_sub {X : Type u} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') : B ⊆ N := by
  cases h <;> simp

private theorem _root_.SSA.Pool.NodeOf.learnt_sub {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸}
    (hD : Supports (↑D : Set 𝔸) σ) {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} (h : NodeOf c l B N c')
    (hact : TAct sem σ.toTbl p l T' p') : N ⊆ D ∪ B := by
  cases h with
  | join =>
    cases hact with
    | join a Q pq hj ha hj' => exact (Cfg.supp_th_stopped hD ha).trans Finset.subset_union_left
  | detach => simp
  | newlock => simp
  | acquire =>
    cases hact with
    | acquire ℓ cl r hh hj hl hj₁ hj' => exact (Cfg.supp_lk_free hD hl).trans Finset.subset_union_left
  | release => simp
  | destroy =>
    cases hact with
    | destroy ℓ R r hj hl hj' => exact (Cfg.supp_lk_free hD hl).trans Finset.subset_union_left

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem tbl_after {T T' T₂ T₂' To : Tbl 𝔸 W Fml} {Pc B : Finset 𝔸} {n : 𝔸}
    (hl : ∀ ℓ, T₂.lk.val ℓ = if ℓ ∈ Pc then T.lk.val ℓ else To.lk.val ℓ)
    (ht : ∀ a, T₂.th.val a = if a ∈ Pc then T.th.val a else To.th.val a)
    (hl' : ∀ m, T₂'.lk.val m = if m = n then T'.lk.val m else T₂.lk.val m)
    (ht' : ∀ m, T₂'.th.val m = if m = n then T'.th.val m else T₂.th.val m)
    (hne : ∀ m, m ≠ n → T'.lk.val m = T.lk.val m ∧ T'.th.val m = T.th.val m)
    (hn : n ∈ Pc ∪ B) (hBn : B ⊆ {n}) :
    (∀ ℓ, T₂'.lk.val ℓ = if ℓ ∈ Pc ∪ B then T'.lk.val ℓ else To.lk.val ℓ) ∧
      (∀ a, T₂'.th.val a = if a ∈ Pc ∪ B then T'.th.val a else To.th.val a) := by
  have hiff : ∀ m, m ≠ n → (m ∈ Pc ∪ B ↔ m ∈ Pc) := fun m hm =>
    ⟨fun h => (Finset.mem_union.1 h).resolve_right fun hb => hm (Finset.mem_singleton.1 (hBn hb)),
      Finset.mem_union_left _⟩
  refine ⟨fun m => ?_, fun m => ?_⟩
  · rw [hl']
    by_cases hm : m = n
    · subst hm; rw [ite_eq_left rfl, ite_eq_left hn]
    · rw [ite_eq_right hm, hl, (hne m hm).1, if_congr (hiff m hm).symm rfl rfl]
  · rw [ht']
    by_cases hm : m = n
    · subst hm; rw [ite_eq_left rfl, ite_eq_left hn]
    · rw [ite_eq_right hm, ht, (hne m hm).2, if_congr (hiff m hm).symm rfl rfl]

private theorem back_own_core (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {t n : 𝔸} {B N : Finset 𝔸}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml}
    (hB : LzBackT M sem E F fz bs gh D σ g x D' σ' x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDx : Supports (↑D : Set 𝔸) x)
    (hfit : FitsAt sem σ g z) (hzD : supp z.1 ⊆ D) (hBD : Disjoint B D)
    (hout : σ.out = FMap.empty) (hBN : N ⊆ D ∪ B) (hNB : B ⊆ N) (hBn : B ⊆ {n})
    (hn : n ∈ gh.Pc ∪ B) (hnB : n ∈ B → σ.lk.val n = none ∧ σ.th.val n = none)
    (hlk₁ : ∀ m, m ≠ n → σ₁.lk.val m = σ.lk.val m)
    (hth₁ : ∀ m, m ≠ n → σ₁.th.val m = σ.th.val m)
    (hst : Step M sem x'.pool (E.part x'.env) t B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x'.pool.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hg₁' : BigJoin (σ₂'.part (E.part x'.env)) σ₂'.slots g₁')
    (hstrip : stripTok (x'.priv ∪ B) g₁' = stripTok x'.priv x'.prod)
    (hpool' : ∀ a, σ₂'.pool.val a = (x.env.pool.pool.val a).orElse fun _ =>
      (σ₁.pool.val a).map fun e => (Tree.bind e.1 fun z => Tree.ret (fz z), e.2))
    (htok' : ∀ a, σ₂'.tok.val a = (x.env.pool.tok.val a).orElse fun _ => σ₁.tok.val a)
    (hout' : σ₂'.out = x.env.pool.out) (hrest' : Join x.env.pool.rest σ₁.rest σ₂'.rest)
    (hlk' : ∀ ℓ, σ₂'.lk.val ℓ =
      if ℓ ∈ gh.Pc ∪ B then σ₁.lk.val ℓ else x.env.pool.lk.val ℓ)
    (hth' : ∀ a, σ₂'.th.val a = if a ∈ gh.Pc ∪ B then σ₁.th.val a else x.env.pool.th.val a) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs (gh.made B) (D ∪ N ∪ supp z.1) σ₁ g x D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'') := by
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hHeap, hD', z', hF'⟩ := hB
  obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hDx
  obtain ⟨hDopool, -, hDoenv, hDofree, -⟩ := LibSt.supports_iff.1 hDenv
  -- the names of the whole of the target: those known, and those that are bound later
  obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
  have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hF'.prod
  have hz'U : supp z'.1 ⊆ D ∪ (pre.map Prod.snd).toFinset := by
    rw [H.w1 _ _ _ hhe]
    refine Finset.union_subset ?_ ?_
    · have h1 := H.w1 _ _ _ hgcc.1
      exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
        Finset.subset_union_left
    · intro m hm
      have hc := supp_fst_subset_part hInv.seenProd (mem_supp_smul.1 hm)
      have hcD : (bdPerm pre)⁻¹ m ∈ D := hInv.seenD hDx hc
      have e1 : m = bdPerm pre ((bdPerm pre)⁻¹ m) := by simp
      rcases bdPerm_mem pre ((bdPerm pre)⁻¹ m) with h | h | h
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
  have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ (pre.map Prod.snd).toFinset := by
    intro m hm
    rw [hbs] at hm
    simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact Finset.mem_union_right _ hm
    · simp only [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨c, hc, rfl⟩ := hm
      exact Finset.mem_union_left _ (hDbound c hc).2
  have hdisj : Disjoint (B \ x'.free) (D' ∪ supp z'.1) := by
    refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨hmB, hmV⟩ := Finset.mem_sdiff.1 hm
    have hmD : m ∉ D := Finset.disjoint_left.1 hBD hmB
    have hmU : m ∈ D ∪ (pre.map Prod.snd).toFinset := by
      rcases Finset.mem_union.1 hm' with h | h
      · rcases Finset.mem_union.1 (hD' h) with h | h
        · exact Finset.mem_union_left _ h
        · exact hbsU h
      · exact hz'U h
    exact hmV (hLib.free.2.2 (Finset.mem_sdiff.2 ⟨(Finset.mem_union.1 hmU).resolve_left hmD, hmD⟩))
  -- the move of the target
  have hDσ₂ : Supports (↑D : Set 𝔸) x'.pool :=
    BackLib.supports_pool H.fzEq hLib hDopool hDσ hInv.pcD
  have hDqE : Supports (↑D : Set 𝔸) x'.env := by
    rw [hLib.env]
    exact hDoenv
  have hlb : LbThr M sem E x' (B \ x'.free) N .quiet
      ⟨σ₂', g₁', x'.env, x'.free \ B, x'.priv ∪ B⟩ :=
    LbThr.own (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv) hst hna
      ⟨D, hDσ₂, hDqE, Finset.disjoint_of_subset_left Finset.inter_subset_left hBD⟩ hg₁'
  have hpart : (SSA.SC.Pool.Env.liberal M sem E F).part
      (⟨σ₂', g₁', x'.env, x'.free \ B, x'.priv ∪ B⟩ : LibSt 𝔸 S W Fml Y E.Q) =
      (SSA.SC.Pool.Env.liberal M sem E F).part x' := hstrip
  have hF'' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part
      (⟨σ₂', g₁', x'.env, x'.free \ B, x'.priv ∪ B⟩ : LibSt 𝔸 S W Fml Y E.Q)) z' := by
    rw [hpart]
    exact hF'
  have hmv : ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc
      (D' ∪ N ∪ supp z'.1, σ', ⟨σ₂', g₁', x'.env, x'.free \ B, x'.priv ∪ B⟩) := fun acc hacc =>
    EMove.mk hF' (Or.inl ⟨hlb, hacc⟩) (Move.quiet (by rw [hpart]))
      ⟨_, hF''⟩ hdisj
  -- the name `n` is no entry of the own table of the rest
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 hInv.seenPool).1
  have hnD : n ∈ gh.Pc ∨ n ∉ D := by
    rcases Finset.mem_union.1 hn with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.disjoint_left.1 hBD h)
  have hnlk : n ∉ x.pool.lk.dom := fun h => by
    rcases hnD with h' | h'
    · exact Finset.disjoint_left.1 hInv.pcApart h' (by simp [h])
    · exact h' (hInv.seenD hDx (FMap.dom_subset_of_supports hTsupp.1 h))
  have hnth : n ∉ x.pool.th.dom := fun h => by
    rcases hnD with h' | h'
    · exact Finset.disjoint_left.1 hInv.pcApart h' (by simp [h])
    · exact h' (hInv.seenD hDx (FMap.dom_subset_of_supports hTsupp.2 h))
  have hfixL : ∀ ℓ ∈ x.pool.lk.dom, bdPerm pre ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.1 hℓ)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ x.pool.th.dom, bdPerm pre a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.2 ha)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_right _ ha))
  have hlkρ : ∀ ℓ, (bdPerm pre • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (bdPerm pre • ·) :=
    FMap.smul_val_fix hfixL
  have hthρ : ∀ a, (bdPerm pre • x.pool).th.val a = (x.pool.th.val a).map (bdPerm pre • ·) :=
    FMap.smul_val_fix hfixT
  have hρl : (bdPerm pre • x.pool).lk.val n = none := by
    rw [hlkρ, FMap.val_eq_none hnlk]
    rfl
  have hρt : (bdPerm pre • x.pool).th.val n = none := by
    rw [hthρ, FMap.val_eq_none hnth]
    rfl
  have hiff : ∀ m, m ≠ n → (m ∈ gh.Pc ∪ B ↔ m ∈ gh.Pc) := fun m hm =>
    ⟨fun h => (Finset.mem_union.1 h).resolve_right fun hb => hm (Finset.mem_singleton.1 (hBn hb)),
      Finset.mem_union_left _⟩
  have hPc' : (gh.made B).Pc = gh.Pc ∪ B := rfl
  refine ⟨_, _, _, ?_, hmv⟩
  refine ⟨pre, hbs, hP, ⟨hPool.pool, hPool.tok, hPool.out, ?_⟩,
    ⟨fun m => ?_, fun m => ?_⟩, ?_, hHeap, ?_, _, hF''⟩
  · -- the rest slot
    obtain ⟨r₀, ph, h1, h2, h3⟩ := hPool.rest
    refine ⟨r₀, ph, h1, ?_, h3⟩
    have e : (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σ₁.th.dom) =
        (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σ.th.dom) := by
      refine Finset.filter_congr fun a ha => ?_
      have hne : a ≠ n := fun e => hnth (e ▸ ha)
      rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hth₁ a hne]
    rw [e]
    exact h2
  · -- the locks of the target
    rw [hTbl.lk m, hPc']
    by_cases hm : m = n
    · subst hm
      rw [hρl]
      simp only [ite_eq_left (Or.inl hn : m ∈ gh.Pc ∪ B ∨ m ∈ x.park.2.2.1.dom)]
      split_ifs with h
      · rfl
      · rcases Finset.mem_union.1 hn with h' | h'
        · exact absurd (Or.inl h') h
        · exact (hnB h').1
    · rw [hlk₁ m hm]
      cases (bdPerm pre • x.pool).lk.val m with
      | some e => rfl
      | none => simp only [hiff m hm]
  · -- the threads of the target
    rw [hTbl.th m, hPc']
    by_cases hm : m = n
    · subst hm
      have hmd : m ∉ (bdPerm pre • x.pool).th.dom := FMap.not_mem_dom_iff.2 hρt
      simp only [ite_eq_right hmd, ite_eq_left (Or.inl hn : m ∈ gh.Pc ∪ B ∨ m ∈ x.park.2.1.dom)]
      split_ifs with h
      · rfl
      · rcases Finset.mem_union.1 hn with h' | h'
        · exact absurd (Or.inl h') h
        · exact (hnB h').2
    · have hd : m ∈ σ₁.th.dom ↔ m ∈ σ.th.dom := by
        rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hth₁ m hm]
      simp only [hth₁ m hm, hd, hiff m hm]
  · -- the liberal environment after the move
    refine ⟨hpool', htok', hout', hrest', fun ℓ => hlk' ℓ, fun a => hth' a, ?_, hLib.env,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · have e : E.part x'.env = E.part x.env.env := congrArg E.part hLib.env
      rw [← e]
      exact hg₁'
    · intro m hm
      exact Finset.mem_sdiff.2 ⟨hLib.free.1 hm, fun h => Finset.disjoint_left.1 hBD h (hDofree hm)⟩
    · intro m hm
      obtain ⟨hmV, hmB⟩ := Finset.mem_sdiff.1 hm
      rcases Finset.mem_union.1 (hLib.free.2.1 hmV) with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨hmU, hmD⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hmU, fun h₁ => ?_⟩)
        simp only [Finset.mem_union] at h₁
        rcases h₁ with (h₁ | h₁) | h₁
        · exact hmD h₁
        · rcases Finset.mem_union.1 (hBN h₁) with h₂ | h₂
          · exact hmD h₂
          · exact hmB h₂
        · exact hmD (hzD h₁)
    · intro m hm
      obtain ⟨hmU, hmD₁⟩ := Finset.mem_sdiff.1 hm
      have hmD : m ∉ D := fun h => hmD₁ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      refine Finset.mem_sdiff.2 ⟨hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hmU, hmD⟩), fun h => hmD₁ ?_⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (hNB h))
    · show x'.priv ∪ B = x.env.priv ∪ (gh.made B).Pc
      rw [hLib.priv, Finset.union_assoc]
      rfl
  · -- the names known in the target
    have hUbs : (pre.map Prod.snd).toFinset ⊆ (bs.map Prod.snd).toFinset := by
      rw [hbs, List.map_append, List.toFinset_append]
      exact Finset.subset_union_left
    have hDD₁ : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact hD'.trans (Finset.union_subset_union hDD₁ subset_rfl)
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left
    · exact hz'U.trans (Finset.union_subset_union hDD₁ hUbs)

private theorem back_fork_x (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {t : 𝔸} {B N : Finset 𝔸}
    {P Q : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBackT M sem E F fz bs gh D σ g x D' σ' x')
    (hInv' : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDq : Supports (↑D : Set 𝔸) x)
    (hfit : FitsAt sem σ g z) (hzD : supp z.1 ⊆ D) (hd : Disjoint B (D ∪ supp z.1))
    (hout : σ.out = FMap.empty)
    (hfork : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p))
    (hst : Step M sem σ g t B N σ₁) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs (gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) σ₁ g x D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'') := by
  have hna0 : ∀ {a' : (thrSigF 𝔸 Fml S).Act}
      {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Z} {p' : Part 𝔸 W Fml},
      σ.pool.val t = some (Tree.node a' κ', p') → a'.kind = Sum.inr .fork := by
    intro a' κ' p' h
    rw [hfork] at h
    exact (congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)).symm
  cases hst with
  | @fork P₀ Q₀ κ₀ p₀ pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨-, -, hDenv, -, -, -, -, -⟩ := LzSt.supports_iff.1 hDq
    obtain ⟨hDopool, -, hDoenv, -, -⟩ := LibSt.supports_iff.1 hDenv
    have haD : a ∉ D := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self a)
      (Finset.mem_union_left _ h)
    have hBD : Disjoint ({a} : Finset 𝔸) D := Finset.disjoint_singleton_left.2 haD
    obtain ⟨pre, hbs, hP', hPool, hTbl, hLib, hHeap, hD', hF'⟩ := hB
    have hDσ₂ : Supports (↑D : Set 𝔸) x'.pool :=
      BackLib.supports_pool H.fzEq hLib hDopool hDσ hInv'.pcD
    have hgE : E.part x'.env = E.part x.env.env := congrArg E.part hLib.env
    have hDgE : Supports (↑D : Set 𝔸) (E.part x.env.env) :=
      supports_iff_supp.2 (H.named.supp_part (hInv'.seenG.trans (hInv'.seenD hDq)) hDoenv)
    have hprod : BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod := by
      rw [hgE]; exact hLib.prod
    have htknD : tkn x'.prod ⊆ D :=
      tkn_subset_of_supports (Cfg.supports_prod hDσ₂ (hgE ▸ hDgE) hprod)
    have hBtkn : Disjoint (tkn x'.prod) {a} := Finset.disjoint_of_subset_left htknD hBD.symm
    have hatk : a ∉ tkn x'.prod := fun h => Finset.disjoint_left.1 hBtkn h (Finset.mem_singleton_self a)
    have hfσ := Cfg.fresh_of_supports hDσ haD
    have hfo := Cfg.fresh_of_supports hDopool haD
    have hfx := Cfg.fresh_of_supports hDσ₂ haD
    -- the new entry, in the merged pool
    obtain ⟨T₂, hact₂, hT₂l, hT₂t⟩ := TAct.lift hact (T₂ := x'.pool.toTbl)
      (hfx.2.2.2.1.trans hfσ.2.2.2.1.symm) (hfx.2.2.2.2.trans hfσ.2.2.2.2.symm)
    -- the thread in the merged pool
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hta : t ≠ a := fun e => hap (e ▸ htm)
    have hto : x.env.pool.pool.val t = none :=
      FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hInv'.libThr h htm
    have ht₂ : x'.pool.pool.val t = some (Tree.node ⟨.inr .fork, (P₀, Q₀)⟩
        (fun r => Tree.bind (κ₀ r) fun z => Tree.ret (fz z)), p₀) := by
      rw [hLib.pool, hto, ht]
      simp [Tree.bind_node]
    have htm₂ : t ∈ x'.pool.pool.dom := FMap.mem_dom_of_eq_some ht₂
    have haz₂ : a ∉ x'.prod.2.2.2.dom := fun h => hatk (by simp [tkn, h])
    have hst₂ := Step.fork (M := M) (sem := sem) (g := E.part x'.env) ht₂ hP hpc hsplit hfx.1 hfx.2.1
      hact₂ hprod haz₂
    have hna : ∀ (k : S.Kind) (v : S.Arg k)
        (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
        (p₁ : Part 𝔸 W Fml),
        x'.pool.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ', p₁) := by
      intro k v κ' p₁ e
      rw [ht₂] at e
      exact absurd (congrArg (fun a => a.kind)
        (Tree.node_act_inj (Prod.mk.inj (Option.some.inj e)).1)) (by simp)
    -- the product of the merged pool after the step
    set cA : Tree (thrSigF 𝔸 Fml S).R Y := Tree.bind (κ₀ (Sum.inr PUnit.unit)) fun z => Tree.ret (fz z)
      with hcA
    set cT : Tree (thrSigF 𝔸 Fml S).R Y := Tree.bind (κ₀ (Sum.inl a)) fun z => Tree.ret (fz z)
      with hcT
    have hts : Slot.thr t ∈ x'.pool.slots := Cfg.thr_mem_slots.2 htm₂
    have has : Slot.thr a ∉ x'.pool.slots := fun h => hfx.1 (Cfg.thr_mem_slots.1 h)
    obtain ⟨E₀, hE₀, hpE⟩ := hprod.take hts
    rw [Cfg.part_thr_of ht₂] at hpE
    obtain ⟨E', hE', hpp⟩ := join_assoc (join_comm hsplit) hpE
    have hts₁ : Slot.thr t ∈ (x'.pool.setThr a cA pc).slots := by
      rw [Cfg.slots_setThr]
      exact Finset.mem_insert_of_mem hts
    have hz₁ : BigJoin (((x'.pool.setThr a cA pc).setThr t cT pp).part (E.part x'.env))
        ((x'.pool.setThr a cA pc).setThr t cT pp).slots x'.prod := by
      rw [Cfg.part_setThr, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts₁,
        Cfg.slots_setThr]
      exact BigJoin.add2 hts has hE₀ hE' hpp
    have ht₁ : ((x'.pool.setThr a cA pc).setThr t cT pp).pool.val t = some (cT, pp) :=
      FMap.val_insert_self _ _ _
    have htm₁ : t ∈ ((x'.pool.setThr a cA pc).setThr t cT pp).pool.dom := FMap.mem_dom_of_eq_some ht₁
    obtain ⟨z₂, hz₂, hstr, hzr⟩ := TAct.prodAt (σ := (x'.pool.setThr a cA pc).setThr t cT pp)
      hact₂ hz₁ (i := .thr t) (Cfg.thr_mem_slots.2 htm₁) (fun _ => by simp) (fun _ => by simp)
      (Cfg.part_thr_of ht₁)
      (fun b hb => by
        have e : b = a := by simpa [Lbl.made] using hb
        subst e
        exact ⟨fun h => hatk (by simp [tkn, h]), fun h => hatk (by simp [tkn, h])⟩)
      (fun _ _ h => by cases h)
    have e := Cfg.setThr_setThr ((x'.pool.setThr a cA pc).withTbl T₂) t cT cT pp pp'
    have htm' : Slot.thr t ∈ (((x'.pool.setThr a cA pc).setThr t cT pp).withTbl T₂).slots :=
      Cfg.thr_mem_slots.2 htm₁
    have hz₃ : BigJoin (((((x'.pool.setThr a cA pc).setThr t cT pp).withTbl T₂).setThr t cT
        pp').part (E.part x'.env))
        ((((x'.pool.setThr a cA pc).setThr t cT pp).withTbl T₂).setThr t cT pp').slots z₂ := by
      rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem htm']
      exact hz₂
    have haz' : a ∉ z₂.2.2.2.dom := by rw [hzr]; exact haz₂
    have hat : Slot.tok a ∉ ((((x'.pool.setThr a cA pc).withTbl T₂).setThr t cT pp).setThr t cT
        pp').slots :=
      fun hm => hfx.2.2.1 (by
        have e1 : ((((x'.pool.setThr a cA pc).withTbl T₂).setThr t cT pp).setThr t cT pp').tok =
            x'.pool.tok := rfl
        rw [← e1]
        exact Cfg.tok_mem_slots.1 hm)
    have hg₁' : BigJoin (((((x'.pool.setThr a cA pc).withTbl T₂).setThr t cT pp').setTok a Q₀).part
        (E.part x'.env)) ((((x'.pool.setThr a cA pc).withTbl T₂).setThr t cT pp').setTok a Q₀).slots
        ((z₂.1, z₂.2.1, z₂.2.2.1, z₂.2.2.2.insert a ⟨Q₀⟩) : Part 𝔸 W Fml) := by
      rw [Cfg.part_setTok, Cfg.slots_setTok, ← e]
      exact BigJoin.put hat hz₃ (join_comm (join_runTok_of_not_mem Q₀ haz'))
    have hstrip : stripTok (x'.priv ∪ {a})
        ((z₂.1, z₂.2.1, z₂.2.2.1, z₂.2.2.2.insert a ⟨Q₀⟩) : Part 𝔸 W Fml) =
        stripTok x'.priv x'.prod :=
      ((stripTok_eq_of_join (A := x'.priv ∪ {a}) (join_runTok_of_not_mem Q₀ haz') rfl
        ((tkn_runTok a Q₀).trans Finset.subset_union_right)).symm.trans
        (stripTok_mono hstr Finset.subset_union_right)).trans (stripTok_union_fresh hBtkn)
    -- the tables after
    obtain ⟨hlk', hth'⟩ := tbl_after (T := σ.toTbl) (T' := T') (T₂ := x'.pool.toTbl) (T₂' := T₂)
      (To := x.env.pool.toTbl) (B := {a}) hLib.lk hLib.th hT₂l hT₂t (fun m hm => (TAct.val_ne hact) hm)
      (Finset.mem_union_right _ (Finset.mem_singleton_self a)) subset_rfl
    have hdom : (T'.lk.dom ∪ T'.th.dom) \ (σ.lk.dom ∪ σ.th.dom) = {a} :=
      hact.dom_new fun m hm => by
        have e : m = a := by simpa [Lbl.made] using hm
        subst e
        exact ⟨FMap.not_mem_dom_iff.2 hfσ.2.2.2.1, FMap.not_mem_dom_iff.2 hfσ.2.2.2.2⟩
    show ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs (gh.made ((T'.lk.dom ∪ T'.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ {a} ∪ supp z.1) ((((σ.setThr a (κ₀ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
          (κ₀ (Sum.inl a)) pp').setTok a Q₀) g x D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'')
    rw [hdom]
    refine back_own_core H ⟨pre, hbs, hP', hPool, hTbl, hLib, hHeap, hD', hF'⟩ hInv' hDσ hDq hfit
      hzD hBD hout Finset.subset_union_right subset_rfl subset_rfl
      (Finset.mem_union_right _ (Finset.mem_singleton_self a))
      (fun _ => ⟨hfσ.2.2.2.1, hfσ.2.2.2.2⟩)
      (fun m hm => ((TAct.val_ne hact) hm).1) (fun m hm => ((TAct.val_ne hact) hm).2) hst₂ hna hg₁' hstrip
      (fun m => ?_) (fun m => ?_) hLib.out hLib.rest hlk' hth'
    · show ((x'.pool.pool.insert a (cA, pc)).insert t (cT, pp')).val m = _
      show _ = (Option.orElse _ fun _ =>
        (((σ.pool.insert a (κ₀ (Sum.inr PUnit.unit), pc)).insert t (κ₀ (Sum.inl a), pp')).val m).map _)
      by_cases hmt : m = t
      · subst hmt
        rw [FMap.val_insert_self, FMap.val_insert_self, hto]
        rfl
      · by_cases hma : m = a
        · subst hma
          rw [FMap.val_insert_of_ne _ hmt, FMap.val_insert_self, FMap.val_insert_of_ne _ hmt,
            FMap.val_insert_self, FMap.val_eq_none hfo.1]
          rfl
        · rw [FMap.val_insert_of_ne _ hmt, FMap.val_insert_of_ne _ hma, FMap.val_insert_of_ne _ hmt,
            FMap.val_insert_of_ne _ hma]
          exact hLib.pool m
    · show (x'.pool.tok.insert a Q₀).val m = Option.orElse _ fun _ => (σ.tok.insert a Q₀).val m
      by_cases hma : m = a
      · subst hma
        rw [FMap.val_insert_self, FMap.val_insert_self, FMap.val_eq_none hfo.2.2.1]
        rfl
      · rw [FMap.val_insert_of_ne _ hma, FMap.val_insert_of_ne _ hma]
        exact hLib.tok m
  | base ht => exact absurd (hna0 ht) (by simp)
  | stop ht => exact absurd (hna0 ht) (fun h => by cases h)
  | stopRest ht => exact absurd (hna0 ht) (fun h => by cases h)
  | ret ht =>
    rw [hfork] at ht
    exact absurd (Prod.mk.inj (Option.some.inj ht)).1.symm (Tree.ret_ne_node _ _ _)
  | join ht => exact absurd (hna0 ht) (fun h => by cases h)
  | detach ht => exact absurd (hna0 ht) (fun h => by cases h)
  | newlock ht => exact absurd (hna0 ht) (fun h => by cases h)
  | acquire ht => exact absurd (hna0 ht) (fun h => by cases h)
  | release ht => exact absurd (hna0 ht) (fun h => by cases h)
  | destroy ht => exact absurd (hna0 ht) (fun h => by cases h)

theorem proof_back_step_fork (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {P Q : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml}
    (hfork : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) :
    BackStepAt M sem E fz own G Rs F bs gh D σ q z t B N σ₁ := by
  intro D' σ' x' hB hInv hK _ hfit hst hd _ hout _ _ _
  exact back_fork_x H hB hInv hK.pool
    (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state) hfit
    (Known.supp_whole hK hfit) hd hout hfork hst

private theorem back_tact_own_x (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {t : 𝔸} {B N : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Z} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBackT M sem E F fz bs gh D σ g x D' σ' x')
    (hInv' : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDq : Supports (↑D : Set 𝔸) x)
    (hfit : FitsAt sem σ g z) (hzD : supp z.1 ⊆ D) (hd : Disjoint B (D ∪ supp z.1))
    (hout : σ.out = FMap.empty)
    (ht : σ.pool.val t = some (c, p)) (hn : NodeOf c l B N c')
    (hact : TAct sem σ.toTbl p l T' p') (hin : l.made ≠ ∅ ∨ (Lbl.ent l) ∈ gh.Pc) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs (gh.made ((((σ.withTbl T').setThr t c' p').lk.dom ∪
        ((σ.withTbl T').setThr t c' p').th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) ((σ.withTbl T').setThr t c' p') g x D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'') := by
  obtain ⟨-, -, hDenv, -, -, -, -, -⟩ := LzSt.supports_iff.1 hDq
  obtain ⟨hDopool, -, hDoenv, -, -⟩ := LibSt.supports_iff.1 hDenv
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hmade : l.made = B := hn.made_eq
  have hBn : B ⊆ {(Lbl.ent l)} := hmade ▸ Lbl.made_subset_ent l
  have hent : (Lbl.ent l) ∈ gh.Pc ∪ B := by
    rcases hin with h | h
    · obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty h
      have e : m = (Lbl.ent l) := Finset.mem_singleton.1 (Lbl.made_subset_ent l hm)
      rw [← hmade, ← e]
      exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ h
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hHeap, hD', hF'⟩ := hB
  -- the names of the merged pool and of its product
  have hDσ₂ : Supports (↑D : Set 𝔸) x'.pool :=
    BackLib.supports_pool H.fzEq hLib hDopool hDσ hInv'.pcD
  have hgE : E.part x'.env = E.part x.env.env := congrArg E.part hLib.env
  have hDgE : Supports (↑D : Set 𝔸) (E.part x.env.env) :=
    supports_iff_supp.2 (H.named.supp_part (hInv'.seenG.trans (hInv'.seenD hDq)) hDoenv)
  have hprod : BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod := by
    rw [hgE]; exact hLib.prod
  have htknD : tkn x'.prod ⊆ D :=
    tkn_subset_of_supports (Cfg.supports_prod hDσ₂ (hgE ▸ hDgE) hprod)
  have hBtkn : Disjoint (tkn x'.prod) B := Finset.disjoint_of_subset_left htknD hBD.symm
  -- the entry of the node is the same in the merged pool
  have hnB : (Lbl.ent l) ∈ B → σ.lk.val (Lbl.ent l) = none ∧ σ.th.val (Lbl.ent l) = none := fun h =>
    have hf := Cfg.fresh_of_supports hDσ (Finset.disjoint_left.1 hBD h)
    ⟨hf.2.2.2.1, hf.2.2.2.2⟩
  have hentT : x'.pool.lk.val (Lbl.ent l) = σ.lk.val (Lbl.ent l) ∧ x'.pool.th.val (Lbl.ent l) = σ.th.val (Lbl.ent l) := by
    rw [hLib.lk, hLib.th]
    by_cases hP' : (Lbl.ent l) ∈ gh.Pc
    · rw [ite_eq_left hP', ite_eq_left hP']; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hP', ite_eq_right hP']
      have hB' : (Lbl.ent l) ∈ B := (Finset.mem_union.1 hent).resolve_left hP'
      have hf := Cfg.fresh_of_supports hDopool (Finset.disjoint_left.1 hBD hB')
      rw [hf.2.2.2.1, hf.2.2.2.2, (hnB hB').1, (hnB hB').2]
      exact ⟨rfl, rfl⟩
  obtain ⟨T₂, hact₂, hT₂l, hT₂t⟩ := TAct.lift hact (T₂ := x'.pool.toTbl) hentT.1 hentT.2
  -- the thread in the merged pool
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hto : x.env.pool.pool.val t = none :=
    FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hInv'.libThr h htm
  have ht₂ : x'.pool.pool.val t = some (Tree.bind c fun z => Tree.ret (fz z), p) := by
    rw [hLib.pool, hto, ht]; rfl
  have htm₂ : t ∈ x'.pool.pool.dom := FMap.mem_dom_of_eq_some ht₂
  have hst₂ := Step.of_nodeOf (M := M) (g := E.part x'.env) ht₂ (NodeOf.bind hn _) hact₂
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p₁ : Part 𝔸 W Fml),
      x'.pool.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p₁) := by
    intro k v κ p₁ e
    rw [ht₂] at e
    exact hn.bind_ne _ k v κ (Prod.mk.inj (Option.some.inj e)).1
  -- the product of the merged pool after the node
  have hacq : ∀ ℓ r, l = .acquire ℓ r → ∀ cz, x'.prod.2.2.1.val ℓ = some cz →
      cz.held = false := by
    intro ℓ r hl cz hcz
    subst hl
    cases hact with
    | acquire _ cl _ hh hj hl hj₁ hj' =>
      have hℓ : ℓ ∈ gh.Pc := by
        rcases Finset.mem_union.1 hent with h | h
        · exact h
        · rw [← hmade] at h; simp [Lbl.made] at h
      refine back_cellFree hLib hInv' hfit.prod hℓ (fun c hc => ?_) cz hcz
      rw [hfit.agree.cells ℓ, hl] at hc
      cases hc
      rfl
  obtain ⟨z₂, hz₂, hstr, -⟩ := TAct.prodAt hact₂ (σ := x'.pool) hprod (i := .thr t)
    (Cfg.thr_mem_slots.2 htm₂) (fun _ => by simp) (fun _ => by simp) (Cfg.part_thr_of ht₂)
    (fun a ha => by
      have h1 : a ∉ tkn x'.prod := fun h => Finset.disjoint_left.1 hBtkn h (hmade ▸ ha)
      exact ⟨fun h => h1 (by simp [tkn, h]), fun h => h1 (by simp [tkn, h])⟩) hacq
  have htm' : Slot.thr t ∈ (x'.pool.withTbl T₂).slots := Cfg.thr_mem_slots.2 htm₂
  have hg₁' : BigJoin (((x'.pool.withTbl T₂).setThr t (Tree.bind c' fun z => Tree.ret (fz z)) p').part
      (E.part x'.env)) ((x'.pool.withTbl T₂).setThr t (Tree.bind c' fun z => Tree.ret (fz z)) p').slots
      z₂ := by
    rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem htm']
    exact hz₂
  have hentP : ({(Lbl.ent l)} : Finset 𝔸) ⊆ x'.priv ∪ B := by
    rw [Finset.singleton_subset_iff, hLib.priv]
    rcases Finset.mem_union.1 hent with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  have hstrip : stripTok (x'.priv ∪ B) z₂ = stripTok x'.priv x'.prod :=
    (stripTok_mono hstr hentP).trans (stripTok_union_fresh hBtkn)
  -- the tables after
  obtain ⟨hlk', hth'⟩ := tbl_after (T := σ.toTbl) (T' := T') (T₂ := x'.pool.toTbl) (T₂' := T₂)
    (To := x.env.pool.toTbl) hLib.lk hLib.th hT₂l hT₂t (fun m hm => (TAct.val_ne hact) hm) hent hBn
  have hdom : ((((σ.withTbl T').setThr t c' p').lk.dom ∪ ((σ.withTbl T').setThr t c' p').th.dom) \
      (σ.lk.dom ∪ σ.th.dom)) = B := by
    refine (hact.dom_new fun m hm => ?_).trans hmade
    have hf := Cfg.fresh_of_supports hDσ (Finset.disjoint_left.1 hBD (hmade ▸ hm))
    exact ⟨FMap.not_mem_dom_iff.2 hf.2.2.2.1, FMap.not_mem_dom_iff.2 hf.2.2.2.2⟩
  rw [hdom]
  refine back_own_core H ⟨pre, hbs, hP, hPool, hTbl, hLib, hHeap, hD', hF'⟩ hInv' hDσ hDq hfit
    hzD hBD hout (hn.learnt_sub hDσ hact) hn.made_sub hBn hent hnB
    (fun m hm => ((TAct.val_ne hact) hm).1) (fun m hm => ((TAct.val_ne hact) hm).2) hst₂ hna hg₁' hstrip
    (fun a => ?_) hLib.tok hLib.out hLib.rest hlk' hth'
  by_cases ha : a = t
  · subst ha
    show ((x'.pool.pool.insert a _).val a) = _
    rw [FMap.val_insert_self, hto]
    show _ = ((σ.pool.insert a (c', p')).val a).map _
    rw [FMap.val_insert_self]
    rfl
  · show ((x'.pool.pool.insert t _).val a) = _
    rw [FMap.val_insert_of_ne _ ha, hLib.pool]
    show _ = (Option.orElse _ fun _ => ((σ.pool.insert t (c', p')).val a).map _)
    rw [FMap.val_insert_of_ne _ ha]

theorem proof_back_step_tact_own (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Z} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hn : NodeOf c l B N c')
    (hact : TAct sem σ.toTbl p l T' p') (hσ₁ : σ₁ = (σ.withTbl T').setThr t c' p')
    (hin : l.made ≠ ∅ ∨ (Lbl.ent l) ∈ gh.Pc) :
    BackStepAt M sem E fz own G Rs F bs gh D σ q z t B N σ₁ := by
  intro D' σ' x' hB hInv hK _ hfit _ hd _ hout _ _ _
  subst hσ₁
  exact back_tact_own_x H hB hInv hK.pool
    (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state) hfit
    (Known.supp_whole hK hfit) hd hout ht hn hact hin

end

end SSA.V710257e1.SC.Pool
