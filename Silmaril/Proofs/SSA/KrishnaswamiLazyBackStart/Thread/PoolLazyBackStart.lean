module

public import Silmaril.SSA.KrishnaswamiLazyBackStart.Thread.PoolLazyBackStart.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStart.lean
   Revision 2e3b0cdc4620ec7283cf76181cbfd911a16b7d46. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2e3b0cdc.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok)
open _root_.SSA.SC.Pool (markHeld markHeld_empty stripTok_empty)
open _root_.SSA.V292a0645.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem st_lk_dom {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} (h : x.pool.toTbl = Tbl.nil) :
    x.pool.lk = FMap.empty := congrArg Tbl.lk h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem st_th_dom {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} (h : x.pool.toTbl = Tbl.nil) :
    x.pool.th = FMap.empty := congrArg Tbl.th h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem st_shown {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} (h : x.pool.toTbl = Tbl.nil)
    (hp : x.priv = ∅) : x.shown = x.prod := by
  unfold LzSt.shown
  rw [hp, st_lk_dom h, FMap.dom_empty, Finset.empty_sdiff, markHeld_empty, stripTok_empty]

omit [NomSepAlg 𝔸 W] in
private theorem st_tkn_supp (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p.2 := by
  intro a ha
  rw [show p.2 = (p.2.1, p.2.2) from rfl, supp_prod, show p.2.2 = (p.2.2.1, p.2.2.2) from rfl,
    supp_prod]
  simp only [tkn, Finset.mem_union] at ha
  rcases ha with (h | h) | h
  · exact Finset.mem_union_left _ (FMap.dom_subset_supp _ h)
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (FMap.dom_subset_supp _ h))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (FMap.dom_subset_supp _ h))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem st_tkn_slot {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) {i : Slot 𝔸} (hi : i ∈ σ.slots) :
    tkn (σ.part g i) ⊆ tkn z := by
  obtain ⟨r, -, hj⟩ := hz.take hi
  exact tkn_subset_of_join hj

private theorem st_fmap_unstrip {β : Type u} [NomCell 𝔸 β] {a b c : FMap 𝔸 β} {P : Finset 𝔸}
    (h : Join (a.without P) b c) (hb : Disjoint b.dom P) :
    ∃ c' : FMap 𝔸 β, Join a b c' ∧ c'.without P = c := by
  have hbP : ∀ n ∈ P, b.val n = none := fun n hn =>
    FMap.val_eq_none fun hm => Finset.disjoint_left.1 hb hm hn
  have hcP : ∀ n ∈ P, c.val n = none := fun n hn => by
    have := FMap.join_iff.1 h n
    simp only [FMap.without, hn, ite_true, hbP n hn] at this
    exact OJoin.none_left_iff.1 this
  refine ⟨⟨(c.dom \ P) ∪ a.dom.filter (· ∈ P), fun n => if n ∈ P then a.val n else c.val n,
    fun n => ?_⟩, ?_, ?_⟩
  · by_cases hn : n ∈ P <;> simp [hn, c.hdom, a.hdom]
  · refine FMap.join_iff.2 fun n => ?_
    by_cases hn : n ∈ P
    · simp only [hn, ite_true, hbP n hn]
      exact OJoin.none_right _
    · have := FMap.join_iff.1 h n
      simp only [FMap.without, hn, ite_false] at this
      simpa only [hn, ite_false] using this
  · refine FMap.ext_val (funext fun n => ?_)
    by_cases hn : n ∈ P
    · simp only [FMap.without, hn, ite_true, hcP n hn]
    · simp only [FMap.without, hn, ite_false]

private theorem st_unstrip {a b c : Part 𝔸 W Fml} {P : Finset 𝔸}
    (h : Join (stripTok P a) b c) (hb : Disjoint (tkn b) P) :
    ∃ c' : Part 𝔸 W Fml, Join a b c' ∧ stripTok P c' = c := by
  obtain ⟨h0, h1, h2, h3⟩ := part_join_iff.1 h
  obtain ⟨c1, j1, e1⟩ := st_fmap_unstrip h1
    (hb.mono_left fun n hn => by simp [tkn, hn])
  obtain ⟨c2, j2, e2⟩ := st_fmap_unstrip h2
    (hb.mono_left fun n hn => by simp [tkn, hn])
  obtain ⟨c3, j3, e3⟩ := st_fmap_unstrip h3
    (hb.mono_left fun n hn => by simp [tkn, hn])
  refine ⟨(c.1, c1, c2, c3), part_join_iff.2 ⟨h0, j1, j2, j3⟩, ?_⟩
  show (c.1, c1.without P, c2.without P, c3.without P) = c
  rw [e1, e2, e3]

private theorem st_swap4 {L : Type*} [SepAlg L] {a b c d ab cd x : L} (h1 : Join a b ab)
    (h2 : Join c d cd) (h3 : Join ab cd x) :
    ∃ ac bd, Join a c ac ∧ Join b d bd ∧ Join ac bd x := by
  obtain ⟨bcd, h4, h5⟩ := join_assoc h1 h3
  obtain ⟨bd, h6, h7⟩ := join_assoc' h4 (join_comm h2)
  obtain ⟨ca, h8, h9⟩ := join_assoc h7 (join_comm h5)
  exact ⟨ca, bd, join_comm h8, h6, join_comm h9⟩

private theorem st_merge {ι L : Type*} [DecidableEq ι] [SepAlg L] {f : ι → L} {s : Finset ι}
    {i : ι} {y b x : L} (hi : i ∈ s) (h : BigJoin f s y) (hy : Join y b x) :
    ∃ c, Join (f i) b c ∧ BigJoin (Function.update f i c) s x := by
  obtain ⟨r, hr, hj⟩ := h.take hi
  obtain ⟨u, hu, hru⟩ := join_assoc (join_comm hj) hy
  exact ⟨u, hu, hr.replace hi (join_comm hru)⟩

private theorem st_rt_dom {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    a.2.2.2.dom ⊆ c.2.2.2.dom := by
  rw [FMap.join_dom (part_join_iff.1 h).2.2.2]
  exact Finset.subset_union_left

private theorem st_rt_clash {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    Disjoint a.2.2.2.dom b.2.2.2.dom := by
  rw [Finset.disjoint_left]
  intro n ha hb
  obtain ⟨u, hu⟩ := FMap.mem_dom_iff.1 ha
  obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hb
  have := FMap.join_iff.1 (part_join_iff.1 h).2.2.2 n
  rw [hu, hv] at this
  obtain ⟨w, hw, -⟩ := OJoin.some_some_iff.1 this
  exact Excl.not_cjoin hw

private def st_mrg {α β : Type u} (m : FMap 𝔸 β) (n : FMap 𝔸 α) (f : α → β) : FMap 𝔸 β :=
  ⟨m.dom ∪ n.dom, fun a => (m.val a).orElse fun _ => (n.val a).map f, fun a => by
    cases e : m.val a <;> simp [e, m.hdom, n.hdom]⟩

private def st_mrg' {β : Type u} (m n : FMap 𝔸 β) : FMap 𝔸 β :=
  ⟨m.dom ∪ n.dom, fun a => (m.val a).orElse fun _ => n.val a, fun a => by
    cases e : m.val a <;> simp [e, m.hdom, n.hdom]⟩

private def st_tblS {X : Type u} (σ : Cfg 𝔸 S W Fml X) : Finset (Slot 𝔸) :=
  σ.lk.dom.image Slot.lock ∪ σ.th.dom.image Slot.ent

private def st_thrS {X : Type u} (σ : Cfg 𝔸 S W Fml X) : Finset (Slot 𝔸) :=
  σ.pool.dom.image Slot.thr ∪ σ.tok.dom.image Slot.tok

omit [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem st_slots {X : Type u} {σ : Cfg 𝔸 S W Fml X} (hout : σ.out.dom = ∅) :
    σ.slots = insert Slot.env (insert Slot.rest (st_tblS σ ∪ st_thrS σ)) := by
  ext i
  cases i <;> simp [Cfg.slots, st_tblS, st_thrS, hout]

theorem BackStart.proof_inv (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hS : BackStart M sem E own G Rs D σ x) :
    BackInvAt M sem E own G Rs ((D, σ, Sum.inl x), ⟨∅⟩) := by
  have _hH := H
  have htbl := hS.tbl
  have hlk := st_lk_dom htbl
  have hth := st_th_dom htbl
  have hsh := st_shown htbl hS.priv
  obtain ⟨z, hz⟩ := hS.fit
  have hold := hS.oldTok z hz
  rw [hsh] at hz
  have hDx : Supports (↑D : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hS.known.state
  have hseenD : x.seen ⊆ D := LzSt.seen_subset hDx
  obtain ⟨s, hGs, hss, hsseen, hsw⟩ := hS.libFix
  have hsenv : Supports (↑x.seen : Set 𝔸) x.env := hss.mono (Finset.coe_subset.2 hsseen)
  have hseenProd : Supports (↑x.seen : Set 𝔸) x.prod :=
    Cfg.supports_prod hS.seenPool (lib_part_supports hsenv) hS.prodOk
  have hpark := hS.park
  have hpriv := hS.priv
  have tz : ∀ {i : Slot 𝔸}, i ∈ σ.slots → Disjoint (tkn (σ.part x.prod i)) x.env.priv :=
    fun hi => hold.mono_left (st_tkn_slot hz.prod hi)
  show BackInv sem own G ⟨∅⟩ D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
    (E.part x.env.env)
  refine
    { prodOk := hS.prodOk
      libProd := hS.libProd
      libFix := ⟨s, hGs, hss, hsseen, hsw⟩
      libThr := hS.libThr
      ownWait := by rw [hlk, hth]; simp
      tkWait := by
        have := hS.shWait
        rw [hsh] at this
        exact this.mono_left (st_tkn_supp _)
      privWait := by rw [hpriv]; exact Finset.disjoint_empty_left _
      seenG := hGs.trans hsseen
      seenD := hseenD
      seenPool := hS.seenPool
      seenProd := hseenProd
      seenEnv := hsenv
      seenWait := hS.seenWait
      seenPriv := by rw [hpriv]; exact Finset.empty_subset _
      conf := hS.conf
      libConf := hS.libConf
      noOwn := hS.noOwn
      parkHeap := by rw [hpark]; rfl
      cpLk := fun ℓ R r h _ => by rw [hlk] at h; exact absurd h (by simp)
      cpFree := fun ℓ R r h _ => by rw [hlk] at h; exact absurd h (by simp)
      deadLk := fun ℓ hℓ => by rw [hpark] at hℓ; exact absurd hℓ (by rw [part_emp]; simp)
      cpTh := fun a ha _ => by rw [hth] at ha; exact absurd ha (by simp)
      deadTh := fun a ha => by rw [hpark] at ha; exact absurd ha (by rw [part_emp]; simp)
      deadThr := fun a ha => by rw [hpark] at ha; exact absurd ha (by rw [part_emp]; simp)
      privApart := by rw [hpriv]; exact Finset.disjoint_empty_left _
      libPrivApart := by
        rw [Finset.disjoint_left]
        intro a hao ha
        refine Finset.disjoint_left.1 hold ?_ hao
        rcases Finset.mem_union.1 ha with ha | ha
        · obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ha
          have hc := hz.agree.cells a
          rw [he] at hc
          have : a ∈ z.2.2.1.dom := FMap.mem_dom_of_eq_some hc
          simp [tkn, this]
        · obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ha
          have hc := hz.agree.hdls a
          rw [he] at hc
          have : a ∈ z.2.1.dom := FMap.mem_dom_of_eq_some hc
          simp [tkn, this]
      pcFree := Finset.disjoint_empty_left _
      pcD := Finset.empty_subset _
      pcApart := Finset.disjoint_empty_left _
      tokOut := fun _ _ _ _ => Finset.disjoint_empty_right _
      tsLkOut := fun ℓ _ R e he => by
        refine ⟨?_, fun _ _ => Finset.disjoint_empty_right _⟩
        rw [Finset.empty_union]
        have := tz (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some he))
        rwa [Cfg.part_lock_of he] at this
      tsThOut := fun a _ Q e he => by
        rw [Finset.empty_union]
        have := tz (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some he))
        rwa [Cfg.part_ent_of he] at this
      tsOld := fun t c p hp => by
        have := tz (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hp))
        rwa [Cfg.part_thr_of hp] at this
      tsEnv := by
        have h1 : Disjoint (tkn (σ.part x.prod Slot.env)) x.env.priv := tz Cfg.env_mem_slots
        have h2 : σ.part x.prod Slot.env = x.prod := rfl
        rw [h2] at h1
        show Disjoint (tkn x.prod) (∅ ∪ x.env.priv)
        rwa [Finset.empty_union]
      privThr := by rw [hpriv]; exact Finset.disjoint_empty_left _
      parkRest := ⟨x.pool.rest, by rw [hpark]; exact join_emp _⟩
      parkLk := fun ℓ hℓ => by rw [hpark] at hℓ; exact absurd hℓ (by rw [part_emp]; simp)
      parkPriv := by rw [hpriv]; exact Finset.disjoint_empty_right _
      bdWait := fun c hc => by rw [hS.bound] at hc; exact absurd hc (by simp)
      tsLkOld := fun ℓ R e he => by
        have := tz (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some he))
        rwa [Cfg.part_lock_of he] at this
      tsThOld := fun a Q e he => by
        have := tz (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some he))
        rwa [Cfg.part_ent_of he] at this
      shWait := hS.shWait
      cpRun := fun a ha _ => by rw [hth] at ha; exact absurd ha (by simp)
      deadRun := fun a ha => by rw [hpark] at ha; exact absurd ha (by rw [part_emp]; simp)
      tkFree := hS.tkFree
      gFree := hS.gFree
      restThr := hS.restThr
      libTok := hS.libTok
      libPrivThr := hS.libPrivThr
      libOld := hS.libOld }

theorem BackStart.proof_target (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hS : BackStart M sem E own G Rs D σ x)
    (hout : σ.out = FMap.empty) {bs : List (𝔸 × 𝔸)} (hP : PrAt bs x) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) := by
  have hI : BackInv sem own G ⟨∅⟩ D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
    (E.part x.env.env) := hS.proof_inv H
  have htbl := hS.tbl
  have hlk := st_lk_dom htbl
  have hth := st_th_dom htbl
  have hsh := st_shown htbl hS.priv
  obtain ⟨pre, hbs, hPr⟩ := hP
  have hbs' : bs = pre := by rw [hbs, hS.bound, List.append_nil]
  subst hbs'
  set ρ := bdPerm bs with hρ
  set U := (bs.map Prod.snd).toFinset with hU
  set o := x.env with ho
  set gE := E.part o.env with hgE
  set gL := stripTok o.priv o.prod with hgL
  have hgL' : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part o = gL := rfl
  -- the whole of the source
  obtain ⟨z, hz⟩ := hS.fit
  have hold := hS.oldTok z hz
  rw [hsh] at hz
  have hzp := hz.prod
  rw [st_slots (by rw [hout]; rfl)] at hzp
  obtain ⟨C, hCs, hxC⟩ := hzp.take (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert (by simp [st_tblS, st_thrS])] at hCs
  obtain ⟨C2, hC2s, hrC⟩ := hCs.take (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert (by simp [st_tblS, st_thrS])] at hC2s
  obtain ⟨Ctbl, Cthr', hCtbl, hCthr', hC2⟩ := hC2s.split (by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [st_tblS, st_thrS, Finset.mem_union, Finset.mem_image] at hi1 hi2
    rcases hi1 with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;>
      rcases hi2 with ⟨b, -, hb⟩ | ⟨b, -, hb⟩ <;> cases hb)
  obtain ⟨Cthr, hCthr, hC⟩ := join_assoc hC2 (join_comm hrC)
  -- the product of the rest
  obtain ⟨R, hR, hgLR⟩ := hS.prodOk.take Cfg.env_mem_slots
  have hgLR' : Join gL R x.prod := hgLR
  -- the part of the pool beside the liberal environment
  obtain ⟨c, bd, hc, -, -⟩ := st_swap4 hgLR' (join_comm hC) hxC
  have htC : Disjoint (tkn Cthr) o.priv :=
    hold.mono_left ((tkn_subset_of_join (join_comm hC)).trans
      (tkn_subset_of_join (join_comm hxC)))
  obtain ⟨J, hJ, hJc⟩ := st_unstrip hc htC
  obtain ⟨J', hJ', hJ'J⟩ := join_assoc' hJ hCthr
  -- the run tokens of the old threads and of the pool are apart
  have htokd : Disjoint o.pool.tok.dom σ.tok.dom := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨Q1, e1⟩ := FMap.mem_dom_iff.1 h1
    obtain ⟨Q2, e2⟩ := FMap.mem_dom_iff.1 h2
    obtain ⟨r1, -, j1⟩ := hS.libProd.take (Cfg.tok_mem_slots.2 h1)
    have hts : Slot.tok t ∈ st_thrS σ := by simp [st_thrS, h2]
    obtain ⟨r2, -, j2⟩ := hCthr'.take hts
    rw [Cfg.part_tok_of e1] at j1
    rw [Cfg.part_tok_of e2] at j2
    have m1 : t ∈ o.prod.2.2.2.dom := st_rt_dom j1 (by simp [runTok])
    have m2 : t ∈ Cthr.2.2.2.dom := st_rt_dom hCthr (st_rt_dom j2 (by simp [runTok]))
    exact Finset.disjoint_left.1 (st_rt_clash hJ) m1 m2
  -- the pool of the liberal environment of the target, with the rest of the old threads
  let C0 : Cfg 𝔸 S W Fml Y := ⟨o.pool.toTbl,
    st_mrg o.pool.pool σ.pool fun e => (Tree.bind e.1 fun z => Tree.ret (fz z), e.2),
    st_mrg' o.pool.tok σ.tok, o.pool.out, o.pool.rest⟩
  have hC0s : C0.slots = o.pool.slots ∪ st_thrS σ := by
    ext i
    cases i <;> simp [C0, Cfg.slots, st_thrS, st_mrg, st_mrg']
  have hC0 : BigJoin (C0.part gE) C0.slots J' := by
    rw [hC0s]
    refine BigJoin.union ?_ (hS.libProd.congr ?_) (hCthr'.congr ?_) hJ'
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [st_thrS, Finset.mem_union, Finset.mem_image] at hi2
      rcases hi2 with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact Finset.disjoint_left.1 hS.libThr (Cfg.thr_mem_slots.1 hi1) ht
      · exact Finset.disjoint_left.1 htokd (Cfg.tok_mem_slots.1 hi1) ht
    · intro i hi
      cases i with
      | thr t =>
        obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 (Cfg.thr_mem_slots.1 hi)
        simp [C0, Cfg.part, st_mrg, he, ho]
      | tok t =>
        obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 (Cfg.tok_mem_slots.1 hi)
        simp [C0, Cfg.part, Cfg.tokPart, st_mrg', he, ho]
      | _ => rfl
    · intro i hi
      simp only [st_thrS, Finset.mem_union, Finset.mem_image] at hi
      rcases hi with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ht
        have hn : o.pool.pool.val t = none :=
          FMap.val_eq_none fun h => Finset.disjoint_left.1 hS.libThr h ht
        simp [C0, Cfg.part, st_mrg, he, hn]
      · obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ht
        have hn : o.pool.tok.val t = none :=
          FMap.val_eq_none fun h => Finset.disjoint_left.1 htokd h ht
        simp [C0, Cfg.part, Cfg.tokPart, st_mrg', he, hn]
  obtain ⟨r, hr, hpr⟩ := st_merge Cfg.rest_mem_slots hC0 hJ'J
  let C1 := C0.setRest r
  have hpr' : BigJoin (C1.part gE) C1.slots J := by
    rw [Cfg.part_setRest, Cfg.slots_setRest]
    exact hpr
  let x' : LibSt 𝔸 S W Fml Y E.Q := ⟨C1, J, o.env, o.free ∪ (U \ D), o.priv⟩
  have hx'part : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x' = c := hJc
  -- the names seen: the permutation fixes the part of the liberal environment and the tokens
  obtain ⟨sx, hGs, hss, hsseen, hsw⟩ := hS.libFix
  have hρgL : ρ • gL = gL := Proph.fix_smul hPr (lib_part_supports hss) hsseen hsw
  have hρtk : ρ • x.prod.2 = x.prod.2 := by
    refine Proph.fix_smul hPr (supp_supports _) ?_ ?_
    · exact supports_iff_supp.1 fun π hπ => congrArg Prod.snd (hI.seenProd π hπ)
    · have := hS.shWait
      rwa [hsh] at this
  -- the state of the model of the whole of the target
  obtain ⟨w, hw⟩ := LzBack.heap_inl H.valSwap H.ownSupp hI hPr C.1 z.1
    (by rw [hsh]; exact (join_comm hxC).1)
  have hCρ : Join C (ρ • x.prod) (w, z.2) := by
    have e : ρ • x.prod = ((ρ • x.prod).1, x.prod.2) := Prod.ext rfl hρtk
    rw [e]
    obtain ⟨-, t1, t2, t3⟩ := part_join_iff.1 (join_comm hxC)
    exact part_join_iff.2 ⟨hw, t1, t2, t3⟩
  have hρx : Join gL (ρ • R) (ρ • x.prod) := by
    have := NomSepAlg.join_smul ρ hgLR'
    rwa [hρgL] at this
  obtain ⟨A, B, hA, hB, hAB⟩ := st_swap4 hC (join_comm hρx) hCρ
  have hBc : B = c := join_func hB (join_comm hc)
  rw [hBc] at hAB
  -- the pool of the target
  let σ' : Cfg 𝔸 S W Fml Y := ⟨σ.toTbl, (ρ • x.pool).pool, (ρ • x.pool).tok, (ρ • x.pool).out,
    ρ • x.pool.rest⟩
  have hρlk : (ρ • x.pool).lk = FMap.empty := by
    show ρ • x.pool.lk = FMap.empty
    rw [hlk, FMap.smul_empty]
  have hρth : (ρ • x.pool).th = FMap.empty := by
    show ρ • x.pool.th = FMap.empty
    rw [hth, FMap.smul_empty]
  have hρR : BigJoin ((ρ • x.pool).part (ρ • gL)) ((ρ • x.pool).slots.erase Slot.env) (ρ • R) := by
    have := Cfg.prod_smul ρ hR
    rwa [Finset.image_erase (MulAction.injective ρ), Slot.smul_env, ← Cfg.slots_smul] at this
  have hσ's : σ'.slots = insert Slot.env (st_tblS σ ∪ (ρ • x.pool).slots.erase Slot.env) := by
    ext i
    cases i <;> simp [σ', Cfg.slots, st_tblS, hlk, hth]
  have hz' : BigJoin (σ'.part c) σ'.slots (w, z.2) := by
    rw [hσ's]
    refine BigJoin.insert (by simp [st_tblS]) (BigJoin.union ?_ (hCtbl.congr ?_) (hρR.congr ?_) hA)
      (join_comm hAB)
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [st_tblS, Finset.mem_union, Finset.mem_image] at hi1
      rcases hi1 with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp [Cfg.slots, hlk, hth] at hi2
    · intro i hi
      simp only [st_tblS, Finset.mem_union, Finset.mem_image] at hi
      rcases hi with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> rfl
    · intro i hi
      cases i with
      | lock ℓ => simp [Cfg.slots, hlk] at hi
      | ent a => simp [Cfg.slots, hth] at hi
      | env => simp at hi
      | _ => rfl
  have hfit : FitsAt sem σ' c (w, z.2) :=
    ⟨hz', ⟨hz.agree.hdls, hz.agree.cells, hz.agree.runs, hz.agree.stopped⟩, hz.good, by
      show Disjoint (ρ • x.pool).pool.dom (ρ • x.pool.out).dom
      rw [hS.rout, FMap.smul_empty]
      exact Finset.disjoint_empty_right _⟩
  -- the state of the liberal environment of the target
  have hLib : BackLib fz U (⟨∅⟩ : BkGh 𝔸).Pc D σ o gE x' :=
    { pool := fun a => rfl
      tok := fun a => rfl
      out := rfl
      rest := hr
      lk := fun ℓ => by simp [x', C1, C0, Cfg.setRest]
      th := fun a => by simp [x', C1, C0, Cfg.setRest]
      prod := hpr'
      env := rfl
      free := ⟨Finset.subset_union_left, subset_rfl, Finset.subset_union_right⟩
      priv := by simp [x'] }
  -- the names
  have hDx : Supports (↑D : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hS.known.state
  have hseenD : x.seen ⊆ D := LzSt.seen_subset hDx
  have hDo : Supports (↑D : Set 𝔸) o := (LzSt.supports_iff.1 hDx).2.2.1
  obtain ⟨hDop, -, hDoe, hDof, hDopr⟩ := LibSt.supports_iff.1 hDo
  have hDσ : Supports (↑D : Set 𝔸) σ := hS.known.pool
  have hGD : G ⊆ D := (hGs.trans hsseen).trans hseenD
  have hDU : D ⊆ D ∪ U := Finset.subset_union_left
  have hρseen : ρ '' (↑x.seen : Set 𝔸) ⊆ ↑(D ∪ U) := by
    rintro _ ⟨a, ha, rfl⟩
    rcases bdPerm_mem bs a with h | h | h
    · show ρ a ∈ D ∪ U
      rw [h]
      exact hDU (hseenD ha)
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      have : ρ a ∈ x.seen := e ▸ hS.seenWait (hPr.wait b hb)
      exact hDU (hseenD this)
    · exact Finset.mem_union_right _ h
  have hρpool : Supports (↑(D ∪ U) : Set 𝔸) (ρ • x.pool) := (hS.seenPool.smul ρ).mono hρseen
  have hσ'D : Supports (↑(D ∪ U) : Set 𝔸) σ' := by
    intro π hπ
    have h1 := hρpool π hπ
    have h2 := hDσ π fun a ha => hπ a (Finset.mem_coe.2 (hDU ha))
    show (⟨π • σ.toTbl, π • (ρ • x.pool).pool, π • (ρ • x.pool).tok, π • (ρ • x.pool).out,
      π • (ρ • x.pool.rest)⟩ : Cfg 𝔸 S W Fml Y) = σ'
    rw [show π • σ.toTbl = σ.toTbl from congrArg Cfg.toTbl h2,
      show π • (ρ • x.pool).pool = (ρ • x.pool).pool from congrArg Cfg.pool h1,
      show π • (ρ • x.pool).tok = (ρ • x.pool).tok from congrArg Cfg.tok h1,
      show π • (ρ • x.pool).out = (ρ • x.pool).out from congrArg Cfg.out h1,
      show π • (ρ • x.pool.rest) = ρ • x.pool.rest from congrArg Cfg.rest h1]
  have hDx'p : Supports (↑D : Set 𝔸) x'.pool :=
    BackLib.supports_pool H.fzEq hLib hDop hDσ (Finset.empty_subset _)
  have hDgE : Supports (↑D : Set 𝔸) gE :=
    supports_iff_supp.2 (H.named.supp_part hGD hDoe)
  have hDJ : Supports (↑D : Set 𝔸) J := Cfg.supports_prod hDx'p hDgE hpr'
  have hx'D : Supports (↑(D ∪ U) : Set 𝔸) x' := by
    refine LibSt.supports_iff.2 ⟨hDx'p.mono (Finset.coe_subset.2 hDU),
      hDJ.mono (Finset.coe_subset.2 hDU), hDoe.mono (Finset.coe_subset.2 hDU), ?_,
      hDopr.trans hDU⟩
    show o.free ∪ (U \ D) ⊆ D ∪ U
    exact Finset.union_subset (hDof.trans hDU)
      ((Finset.sdiff_subset).trans Finset.subset_union_right)
  refine ⟨σ', x', ⟨bs, hbs, hPr, ?_, ?_, hLib, ?_, subset_rfl, ⟨(w, z.2), ?_⟩⟩, ?_, rfl⟩
  · -- the pool of the target
    refine ⟨rfl, rfl, rfl, ⟨x.pool.rest, emp, ?_, ?_, ?_⟩⟩
    · rw [hS.park]
      exact join_emp _
    · rw [hth]
      exact BigJoin.empty
    · show Join (ρ • x.pool.rest) (ρ • emp) (ρ • x.pool.rest)
      rw [NomSepAlg.smul_emp]
      exact join_emp _
  · -- the table of the target
    refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · rw [hρlk, hS.park]
      simp [part_emp]
      rfl
    · rw [hρth, hS.park]
      simp [part_emp]
      rfl
  · -- the state of the model
    exact LzBack.heap_inl H.valSwap H.ownSupp hI hPr
  · rw [hx'part]
    exact hfit
  · exact ⟨(SSA.SC.Pool.Env.Named.liberal H.w1 H.pers H.equiv H.noInv H.semEq H.named
      (fun _ _ _ h => h)).mono (hGD.trans hDU), hσ'D, hx'D⟩

theorem proof_back_inf_start (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hS : BackStart M sem E own G Rs D σ x)
    (hInf : (sys M sem (Env.lazyOf M sem E G Rs)).Inf (D, σ, Sum.inl x))
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    ∃ (bs : List (𝔸 × 𝔸)) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
      PrAt bs x ∧
      LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf
        (D ∪ (bs.map Prod.snd).toFinset, σ', x') := by
  obtain ⟨bs, hpr, hall⟩ := back_inf H hInf hout hsafe hS.known (hS.proof_inv H)
  obtain ⟨σ', x', hB, hK, hfree⟩ := hS.proof_target H (hout _ (Sys.Reach.refl _)) hpr
  exact ⟨bs, σ', x', hpr, hB, hK, hfree, hall _ σ' x' hB⟩

end

end SSA.V2e3b0cdc.SC.Pool
