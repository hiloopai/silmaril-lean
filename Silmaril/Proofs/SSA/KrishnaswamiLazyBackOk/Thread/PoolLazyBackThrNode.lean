module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackThrNode.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

private def TgtOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ρ : FinPerm 𝔸) (Pc : Finset 𝔸)
    (σ σ₁ : Cfg 𝔸 S W Fml Z) {Q : Type u} [MulAction (FinPerm 𝔸) Q] (x₁ : LzSt 𝔸 S W Fml Y Q)
    (σ' : Cfg 𝔸 S W Fml Y) (gT : Part 𝔸 W Fml) (N : Finset 𝔸) : Prop :=
  ∃ (σ'' : Cfg 𝔸 S W Fml Y) (t : 𝔸) (N₀ : Finset 𝔸), Step M sem σ' gT t ∅ N₀ σ'' ∧ N₀ ⊆ N ∧
    BackPool ρ σ₁ x₁ σ'' ∧ BackTbl ρ Pc σ₁ x₁ σ'' ∧ σ₁.pool = σ.pool ∧ σ₁.tok = σ.tok ∧
    σ₁.rest = σ.rest ∧ (∀ a ∈ Pc, σ₁.lk.val a = σ.lk.val a) ∧ (∀ a ∈ Pc, σ₁.th.val a = σ.th.val a)

private theorem back_finish (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D N : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {z' : Part 𝔸 W Fml}
    (hbs : bs = pre ++ x.bound) (hP : Proph pre x)
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env))
    (hD' : D' ⊆ D ∪ (bs.map Prod.snd).toFinset)
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hzD : supp z.1 ⊆ D) (hNs : N ⊆ x.seen)
    (hzU : supp z'.1 ⊆ D ∪ (bs.map Prod.snd).toFinset)
    (hT : TgtOk M sem (bdPerm pre) gh.Pc σ σ₁ x σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') N) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs gh (D ∪ N ∪ supp z.1) σ₁ x.shown x D'' σ'' x'' ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') := by
  obtain ⟨σ'', t, N₀, hst, hN₀, hPool₁, hTbl₁, hpool, htok, hrest, hlk, hth⟩ := hT
  refine ⟨D' ∪ N₀ ∪ supp z'.1, σ'', x', ⟨pre, hbs, hP, hPool₁, hTbl₁, ?_,
    fun h w hj => LzBack.heap_inl H.valSwap H.ownSupp hInv₁ hP h w hj, ?_,
    Step.fits hst ⟨z', hF'⟩⟩, Sys.Reach.step (EStep.mk hF' hst (Finset.disjoint_empty_left _))⟩
  · refine ⟨fun a => by rw [hLib.pool a, hpool], fun a => by rw [hLib.tok a, htok], hLib.out,
      hrest ▸ hLib.rest, fun ℓ => ?_, fun a => ?_, hLib.prod, hLib.env, ⟨hLib.free.1, ?_, ?_⟩,
      hLib.priv⟩
    · rw [hLib.lk ℓ]
      split_ifs with h
      · exact (hlk ℓ h).symm
      · rfl
    · rw [hLib.th a]
      split_ifs with h
      · exact (hth a h).symm
      · rfl
    · intro n hn
      rcases Finset.mem_union.1 (hLib.free.2.1 hn) with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨hnU, hnD⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hnU, fun h₁ => ?_⟩)
        rcases Finset.mem_union.1 h₁ with h₂ | h₂
        · rcases Finset.mem_union.1 h₂ with h₃ | h₃
          · exact hnD h₃
          · simp only [List.mem_toFinset, List.mem_map] at hnU
            obtain ⟨b, hb, rfl⟩ := hnU
            exact hP.seen b hb (hNs h₃)
        · exact hnD (hzD h₂)
    · intro n hn
      obtain ⟨hnU, hnD⟩ := Finset.mem_sdiff.1 hn
      exact hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hnU, fun h => hnD
        (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩)
  · have h1 : D ∪ (bs.map Prod.snd).toFinset ⊆ D ∪ N ∪ supp z.1 ∪ (bs.map Prod.snd).toFinset :=
      Finset.union_subset_union (Finset.subset_union_left.trans Finset.subset_union_left) subset_rfl
    refine Finset.union_subset (Finset.union_subset (hD'.trans h1) ?_) (hzU.trans h1)
    intro n hn
    have := hN₀ hn
    simp only [Finset.mem_union]
    tauto

private theorem back_tgt_supp (hW : NomSepAlg.W1 𝔸 W) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml}
    (hbs : bs = pre ++ x.bound) (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
      (E.part x.env.env))
    (hout : σ.out = FMap.empty) (hfit : FitsAt sem σ g z) (hzD : supp z.1 ⊆ D)
    (hDx : Supports (↑D : Set 𝔸) x)
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z') :
    supp z'.1 ⊆ D ∪ (bs.map Prod.snd).toFinset := by
  obtain ⟨-, -, -, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hDx
  obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
  have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hF'.prod
  have hUbs : (pre.map Prod.snd).toFinset ⊆ (bs.map Prod.snd).toFinset := by
    rw [hbs, List.map_append, List.toFinset_append]
    exact Finset.subset_union_left
  rw [hW _ _ _ hhe]
  refine Finset.union_subset ?_ ?_
  · have h1 := hW _ _ _ hgcc.1
    exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
      Finset.subset_union_left
  · intro n hn
    have hc := supp_fst_subset_part hInv.seenProd (mem_supp_smul.1 hn)
    have hcD : (bdPerm pre)⁻¹ n ∈ D := hInv.seenD hc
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
      exact Finset.mem_union_right _ (hUbs h)

private def EntOk : SSA.Pool.Lbl 𝔸 W Fml → Tbl 𝔸 W Fml → Prop
  | .join a pq, T => ∃ Q, T.th.val a = some (Q, .stopped pq)
  | .detach a, T => T.th.val a ≠ none
  | .acquire ℓ r, T => ∃ R, T.lk.val ℓ = some (R, .free r)
  | .release ℓ _, T => ∃ R, T.lk.val ℓ = some (R, .held)
  | .destroy ℓ r, T => ∃ R, T.lk.val ℓ = some (R, .free r)
  | _, _ => True

private theorem _root_.SSA.Pool.TAct.entOk {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : EntOk l T := by
  cases h with
  | join a Q pq _ h2 _ => exact ⟨Q, h2⟩
  | detach a Q e _ _ h3 _ => simp [EntOk, h3]
  | acquire ℓ cl r _ _ h3 _ _ => exact ⟨_, h3⟩
  | release ℓ cl pR _ _ h3 _ _ _ => exact ⟨_, h3⟩
  | destroy ℓ R r _ h2 _ => exact ⟨_, h2⟩
  | _ => trivial

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem EntOk.congr {l : SSA.Pool.Lbl 𝔸 W Fml} {T T₂ : Tbl 𝔸 W Fml} (h : EntOk l T)
    (hlk : T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l)) : EntOk l T₂ := by
  cases l <;> simp only [EntOk, Lbl.ent] at h hlk hth ⊢ <;> first | rw [hlk]; exact h |
    rw [hth]; exact h

private theorem _root_.SSA.Pool.TAct.frame_ent {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (b : 𝔸) (hb : b ≠ Lbl.ent l) :
    T'.lk.val b = T.lk.val b ∧ T'.th.val b = T.th.val b := by
  cases h <;> simp only [Lbl.ent] at hb <;>
    simp [Tbl.thIns, Tbl.thDel, Tbl.lkIns, Tbl.lkDel, FMap.val_insert_of_ne _ hb,
      FMap.val_erase_of_ne _ hb]

private theorem _root_.SSA.Pool.TAct.ent_det {T₁ T₁' T₂ T₂' : Tbl 𝔸 W Fml} {p₁ p₁' p₂ p₂' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h₁ : TAct sem T₁ p₁ l T₁' p₁') (h₂ : TAct sem T₂ p₂ l T₂' p₂')
    (hlk : T₁.lk.val (Lbl.ent l) = T₂.lk.val (Lbl.ent l))
    (hth : T₁.th.val (Lbl.ent l) = T₂.th.val (Lbl.ent l)) :
    T₁'.lk.val (Lbl.ent l) = T₂'.lk.val (Lbl.ent l) ∧
      T₁'.th.val (Lbl.ent l) = T₂'.th.val (Lbl.ent l) := by
  cases h₁ with
  | fork a Q _ _ =>
    cases h₂
    simp only [Lbl.ent] at hlk ⊢
    simp [Tbl.thIns, hlk]
  | stop a Q pq h1 _ _ =>
    cases h₂ with
    | stop _ Q' _ h1' _ _ =>
      simp only [Lbl.ent] at hlk hth ⊢
      rw [h1, h1'] at hth
      obtain rfl : Q = Q' := (Prod.mk.inj (Option.some.inj hth)).1
      simp [Tbl.thIns, hlk]
  | join a Q pq _ _ _ =>
    cases h₂
    simp only [Lbl.ent] at hlk ⊢
    simp [Tbl.thDel, hlk]
  | detach a Q e _ _ _ _ =>
    cases h₂
    simp only [Lbl.ent] at hlk ⊢
    simp [Tbl.thDel, hlk]
  | newlock ℓ R pR _ _ _ _ _ =>
    cases h₂
    simp only [Lbl.ent] at hth ⊢
    simp [Tbl.lkIns, hth]
  | acquire ℓ cl r _ _ h3 _ _ =>
    cases h₂ with
    | acquire _ cl' _ _ _ h3' _ _ =>
      simp only [Lbl.ent] at hlk hth ⊢
      rw [h3, h3'] at hlk
      have e : cl.fml = cl'.fml := (Prod.mk.inj (Option.some.inj hlk)).1
      simp [Tbl.lkIns, hth, e]
  | release ℓ cl pR _ _ h3 _ _ _ =>
    cases h₂ with
    | release _ cl' _ _ _ h3' _ _ _ =>
      simp only [Lbl.ent] at hlk hth ⊢
      rw [h3, h3'] at hlk
      have e : cl.fml = cl'.fml := (Prod.mk.inj (Option.some.inj hlk)).1
      simp [Tbl.lkIns, hth, e]
  | destroy ℓ R r _ _ _ =>
    cases h₂
    simp only [Lbl.ent] at hth ⊢
    simp [Tbl.lkDel, hth]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem _root_.SSA.Pool.TAct.retable {T₀ T₀' T : Tbl 𝔸 W Fml} {p p' z' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {B N : Finset 𝔸}
    (h : TAct sem T₀ p l T₀' p') (hn : NodeOf c l B N c') (hm : l.made = ∅) (he : EntOk l T)
    (ha : T.Agree z') (hg : T.Good sem) (hs : Sub p z') : ∃ T', TAct sem T p l T' p' := by
  cases h with
  | fork => cases hn
  | stop => cases hn
  | newlock => simp [Lbl.made] at hm
  | join a Q pq h1 h2 h3 =>
    obtain ⟨Q', hQ'⟩ := he
    have e1 := hdl_sub (Sub.trans (Sub.of_join_right h1) hs)
    rw [ha.hdls a, hQ'] at e1
    obtain rfl : Q' = Q := congrArg Excl.val (Option.some.inj e1)
    exact ⟨_, TAct.join a Q' pq h1 hQ' h3⟩
  | detach a Q e h1 h2 h3 h4 =>
    obtain ⟨⟨Q', e'⟩, hQ'⟩ := Option.ne_none_iff_exists'.1 he
    have e1 := hdl_sub (Sub.trans (Sub.of_join_right h1) hs)
    rw [ha.hdls a, hQ'] at e1
    obtain rfl : Q' = Q := congrArg Excl.val (Option.some.inj e1)
    refine ⟨_, TAct.detach a Q' e' h1 h2 hQ' ?_⟩
    cases e' with
    | running => rfl
    | stopped q => exact h2 q (hg.stopped a Q' q hQ')
  | acquire ℓ cl r h1 h2 h3 h4 h5 =>
    obtain ⟨R, hR⟩ := he
    have e1 := (cell_sub_full (Sub.trans (Sub.of_join_right h2) hs)
      (by rw [ha.cells ℓ, hR]; rfl)).1
    exact ⟨_, TAct.acquire ℓ cl r h1 h2 (by rw [hR, e1]) h4 h5⟩
  | release ℓ cl pR h1 h2 h3 h4 h5 h6 =>
    obtain ⟨R, hR⟩ := he
    have e1 := (cell_sub_full (Sub.trans (Sub.of_join_right h2) hs)
      (by rw [ha.cells ℓ, hR]; rfl)).1
    exact ⟨_, TAct.release ℓ cl pR h1 h2 (by rw [hR, e1]) h4 h5 h6⟩
  | destroy ℓ R₀ r h1 h2 h3 =>
    obtain ⟨R, hR⟩ := he
    have e1 := (cell_sub_full (Sub.trans (Sub.of_join_right h1) hs)
      (by rw [ha.cells ℓ, hR]; rfl)).1
    simp only [LCell.full_fml] at e1
    subst e1
    exact ⟨_, TAct.destroy ℓ R₀ r h1 hR h3⟩

private theorem hdl_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} (h : Join a b c) (ha : n ∈ a.2.1.dom)
    (hb : n ∈ b.2.1.dom) : False := by
  have h1 := FMap.join_iff.1 (part_join_iff.1 h).2.1 n
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
  obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 hb
  rw [hx, hy] at h1
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact Excl.not_cjoin hc

private theorem cell_full_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} {s : Bool} {R : Fml} (h : Join a b c)
    (ha : n ∈ a.2.2.1.dom) (hb : b.2.2.1.val n = some (LCell.full s R)) : False := by
  have h1 := cells_at h n
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
  rw [hx, hb] at h1
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact LCell.not_cjoin_full hc

private theorem tkn_mono {a c : Part 𝔸 W Fml} (h : Sub a c) : tkn a ⊆ tkn c := by
  obtain ⟨r, hr⟩ := h
  exact tkn_subset_of_join (join_comm hr)

private theorem hdl_mono {a c : Part 𝔸 W Fml} (h : Sub a c) {n : 𝔸} (hn : n ∈ a.2.1.dom) : n ∈ c.2.1.dom := by
  obtain ⟨r, hr⟩ := h
  rw [FMap.join_dom (part_join_iff.1 hr).2.1]
  exact Finset.mem_union_right _ hn

private theorem cell_mono {a c : Part 𝔸 W Fml} (h : Sub a c) {n : 𝔸} (hn : n ∈ a.2.2.1.dom) :
    n ∈ c.2.2.1.dom := by
  obtain ⟨r, hr⟩ := h
  rw [FMap.join_dom (part_join_iff.1 hr).2.2.1]
  exact Finset.mem_union_right _ hn

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem thr_park_apart {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g z p r₀ k : Part 𝔸 W Fml} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (hz : BigJoin (σ₂.part g) σ₂.slots z)
    (hs : σ₂.pool.val s = some (c, p)) (hk : Join r₀ k σ₂.rest) :
    ∃ E, Join p E z ∧ Sub k E := by
  obtain ⟨e, E, -, hrE, -, hpE⟩ := BigJoin.take2 (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
    Cfg.rest_mem_slots (by intro h; cases h) hz
  rw [Cfg.part_thr_of hs] at hpE
  exact ⟨E, hpE, Sub.trans ⟨r₀, hk⟩ (Sub.of_join_left hrE)⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem thr_sub {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g z p : Part 𝔸 W Fml} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (hz : BigJoin (σ₂.part g) σ₂.slots z)
    (hs : σ₂.pool.val s = some (c, p)) : Sub p z := by
  obtain ⟨R, -, hR⟩ := Cfg.take_thr hz hs
  exact Sub.of_join_left hR

omit [Infinite 𝔸] [Nominal 𝔸 Z] in
private theorem BackTbl.update {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem phantom_congr {Q : Type u} {σ σ₁ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y Q}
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

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem FMap.smul_val_fixed {β : Type*} [MulAction (FinPerm 𝔸) β] {ρ : FinPerm 𝔸} {n : 𝔸}
    (hn : ρ n = n) (m : FMap 𝔸 β) : (ρ • m).val n = (m.val n).map fun b => ρ • b := by
  have := FMap.smul_val_apply ρ m n
  rwa [hn] at this

omit [Infinite 𝔸] in
private theorem rhs_lk_eq {Q : Type u} {ρ : FinPerm 𝔸} {Pc : Finset 𝔸} {y : LzSt 𝔸 S W Fml Y Q} {n : 𝔸}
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

omit [Infinite 𝔸] in
private theorem rhs_th_eq {Q : Type u} {ρ : FinPerm 𝔸} {Pc : Finset 𝔸} {y : LzSt 𝔸 S W Fml Y Q} {n : 𝔸}
    (X Xo : Option (Fml × ThrE (Part 𝔸 W Fml))) (P : Prop) [Decidable P]
    (h1 : n ∉ (ρ • y.pool).th.dom) (h2 : n ∉ Pc) (h3 : n ∉ y.park.2.1.dom) :
    (if n ∈ (ρ • y.pool).th.dom then (if P then Xo else none)
      else if n ∈ Pc ∨ n ∈ y.park.2.1.dom then none else X) = X := by
  rw [ite_eq_right h1, ite_eq_right (by tauto)]

private theorem BackInv.not_pc {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) {n : 𝔸} (h : n ∈ tkn x.prod) : n ∉ gh.Pc :=
  fun h' => Finset.disjoint_left.1 hI.tsEnv h (Finset.mem_union_left _ h')

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem mem_tkn_hdl {x : Part 𝔸 W Fml} {n : 𝔸} (h : n ∈ x.2.1.dom) : n ∈ tkn x := by
  unfold tkn
  simp [h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem mem_tkn_cell {x : Part 𝔸 W Fml} {n : 𝔸} (h : n ∈ x.2.2.1.dom) : n ∈ tkn x := by
  unfold tkn
  simp [h]

private theorem hdl_mem_of_join {p₀ p : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml} (h : Join p₀ (hdl W a Q) p) :
    a ∈ p.2.1.dom :=
  hdl_mono (Sub.of_join_right h) (by simp [hdl])

private theorem cell_mem_of_join {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {c : LCell Fml}
    (h : Join p₀ (cell W ℓ c) p) : ℓ ∈ p.2.2.1.dom :=
  cell_mono (Sub.of_join_right h) (by simp [cell])

private theorem lk_conds {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    {ρ : FinPerm 𝔸} {ℓ : 𝔸}
    (hI : BackInv sem own G gh D σ y gL gE) (hent : ρ ℓ = ℓ) (hσ : ℓ ∈ σ.lk.dom)
    (hcp : ∀ R r, y.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ y.priv → False)
    (hnPc : ℓ ∉ gh.Pc) (hpk : ℓ ∉ y.park.2.2.1.dom) :
    (∀ e, (ρ • y.pool).lk.val ℓ = some e → ℓ ∉ y.priv ∧ e.2.isHeld = true) ∧
      ((ρ • y.pool).lk.val ℓ = none → ℓ ∉ gh.Pc ∧ ℓ ∉ y.park.2.2.1.dom) := by
  have hOL := FMap.smul_val_fixed hent y.pool.lk
  have hpriv : ℓ ∉ y.priv := fun hp =>
    Finset.disjoint_left.1 hI.privApart hp (Finset.mem_union_left _ hσ)
  refine ⟨fun e he => ⟨hpriv, ?_⟩, fun _ => ⟨hnPc, hpk⟩⟩
  have he' : (ρ • y.pool.lk).val ℓ = some e := he
  rw [hOL] at he'
  obtain ⟨⟨R₀, e₀⟩, he₀, rfl⟩ := Option.map_eq_some_iff.1 he'
  cases e₀ with
  | free r₀ => exact (hcp R₀ r₀ he₀ hpriv).elim
  | held => rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem thr_prod_stop_out {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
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
private theorem thr_prod_stopRest {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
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

private theorem part_emp_of_stop {g₀ g₁' p M : Part 𝔸 W Fml} {P H : Finset 𝔸} {a : 𝔸} {Q Q' : Fml}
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

private theorem stop_pre {Q₀ : Type u} [MulAction (FinPerm 𝔸) Q₀] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {ρ : FinPerm 𝔸} {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q₀)}
    {σ' : Cfg 𝔸 S W Fml Y} {gL gE : Part 𝔸 W Fml} {s : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q Q' : Fml}
    (hPool : BackPool ρ σ y σ') (hTbl : BackTbl ρ gh.Pc σ y σ') (hInv : BackInv sem own G gh D σ y gL gE)
    (ht : y.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : y.pool.tok.val s = some Q) (hrun : y.shown.2.2.2.val s = some ⟨Q'⟩)
    (hfix : ∀ a ∈ (Lbl.stop s p : SSA.Pool.Lbl 𝔸 W Fml).names, ρ a = a) :
    Q' = Q ∧ s ∉ y.priv ∧ ρ s = s ∧ ρ • p = p ∧ s ∉ (ρ • y.pool).th.dom ∧ s ∉ gh.Pc ∧
      s ∉ y.park.2.1.dom ∧ σ'.th.val s = σ.th.val s ∧
      σ'.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ (fun r => ρ • κ (ρ⁻¹ • r)), p) ∧
      σ'.tok.val s = some (ρ • Q) := by
  have hs : ρ s = s := hfix s (by simp [Lbl.names])
  have hp : ρ • p = p := smul_eq_of_fixes_supp fun a ha => hfix a (by simp [Lbl.names, ha])
  have hprodQ : y.prod.2.2.2.val s = some ⟨Q⟩ := Cfg.tok_whole hInv.prodOk htok
  have hrun' : (if s ∈ y.priv then none else y.prod.2.2.2.val s) = some ⟨Q'⟩ := hrun
  have hpriv : s ∉ y.priv := fun h => by rw [ite_eq_left h] at hrun'; cases hrun'
  rw [ite_eq_right hpriv, hprodQ] at hrun'
  have hQ : Q' = Q := by cases hrun'; rfl
  have hsdom : s ∈ y.pool.pool.dom := FMap.mem_dom_of_eq_some ht
  have hnown : s ∉ y.pool.th.dom := fun h => (hInv.cpTh s h hpriv).2.1 hsdom
  have hnown' : s ∉ (ρ • y.pool).th.dom := by
    rw [FMap.mem_dom_iff]
    rintro ⟨e, he⟩
    have : (ρ • y.pool.th).val s = some e := he
    rw [FMap.smul_val_fixed hs, FMap.not_mem_dom_iff.1 hnown] at this
    simp at this
  have hnPc : s ∉ gh.Pc := hInv.not_pc (by unfold tkn; simp [FMap.mem_dom_of_eq_some hprodQ])
  have hnpark : s ∉ y.park.2.1.dom := fun h => (hInv.deadThr s h).2 hsdom
  refine ⟨hQ, hpriv, hs, hp, hnown', hnPc, hnpark, ?_, ?_, ?_⟩
  · rw [hTbl.th s]
    exact rhs_th_eq _ _ _ hnown' hnPc hnpark
  · rw [hPool.pool]
    have := FMap.smul_val_of_some ρ ht
    rw [hs, Prod.smul_mk, hp] at this
    show (ρ • y.pool.pool).val s = _
    rw [this, Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) ρ (.inr .stop) PUnit.unit κ]
    rfl
  · rw [hPool.tok]
    show (ρ • y.pool.tok).val s = _
    rw [FMap.smul_val_fixed hs, htok]
    rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem thIns_th_ne {X : Type u} {σ : Cfg 𝔸 S W Fml X} {s b : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hb : b ≠ s) : (σ.withTbl (σ.toTbl.thIns s e)).th.val b = σ.th.val b :=
  FMap.val_insert_of_ne _ hb _

omit [Nominal 𝔸 Z] in
private theorem tgt_ret {pre : List (𝔸 × 𝔸)} {Pc : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml}
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σ' : Cfg 𝔸 S W Fml Y} {gT g₁' : Part 𝔸 W Fml}
    {s : 𝔸} {x : Y} {p : Part 𝔸 W Fml} {sn N : Finset 𝔸}
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) Pc σ y σ')
    (ht : y.pool.pool.val s = some (Tree.ret x, p)) (hmv : Move sem σ g .quiet σ₁ g₁) :
    TgtOk M sem (bdPerm pre) Pc σ σ₁
      (⟨(y.pool.dropThr s).putOut s x p, g₁', y.env, y.wait, y.priv, y.bound, sn, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ' gT N := by
  cases hmv
  set ρ := bdPerm pre
  have ht' : σ'.pool.val (ρ s) = some (Tree.ret (ρ • x), ρ • p) := by
    rw [hPool.pool]
    exact (FMap.smul_val_of_some ρ ht).trans (congrArg (fun c => some (c, ρ • p)) (Tree.smul_ret ρ x))
  have e : ρ • ((y.pool.dropThr s).putOut s x p) =
      ((ρ • y.pool).dropThr (ρ s)).putOut (ρ s) (ρ • x) (ρ • p) := by
    rw [Cfg.smul_putOut, Cfg.smul_dropThr]
  refine ⟨_, _, _, Step.ret ht', Finset.empty_subset _, ⟨?_, ?_, ?_, ?_⟩, ⟨hTbl.lk, hTbl.th⟩,
    rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · show σ'.pool.erase (ρ s) = (ρ • ((y.pool.dropThr s).putOut s x p)).pool
    rw [e, hPool.pool]
    rfl
  · show σ'.tok = (ρ • ((y.pool.dropThr s).putOut s x p)).tok
    rw [e, hPool.tok]
    rfl
  · show σ'.out.insert (ρ s) (ρ • x, ρ • p) = (ρ • ((y.pool.dropThr s).putOut s x p)).out
    rw [e, hPool.out]
    rfl
  · exact hPool.rest

private theorem tgt_node (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸} {pre : List (𝔸 × 𝔸)}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ' : Cfg 𝔸 S W Fml Y} {gT z' gL gE g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml} {lb : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} {T₀ T₀' : Tbl 𝔸 W Fml} {sn : Finset 𝔸}
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hInv : BackInv sem own G gh D σ y gL gE) (hF' : FitsAt sem σ' gT z')
    (ht : y.pool.pool.val s = some (c, p)) (hn : NodeOf c lb B N c')
    (hact : TAct sem T₀ p lb T₀' p') (hmade : lb.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), lb = .release ℓ r → y.pool.lk.val ℓ = none)
    (hmv : Move sem σ g (.node lb) σ₁ g₁) (hfix : ∀ a ∈ lb.names, bdPerm pre a = a) :
    TgtOk M sem (bdPerm pre) gh.Pc σ σ₁
      (⟨y.pool.setThr s c' p', g₁', y.env, y.wait, y.priv, y.bound, sn, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ' gT N := by
  set ρ := bdPerm pre with hρ
  cases hmv with
  | @node _ _ T' hE _ =>
  have hTs := hE.tact_of_plain hn.plain
  have hlb : ρ • lb = lb := Lbl.supports_iff.2 (subset_refl _) ρ fun a ha => hfix a ha
  have hB : B = ∅ := by cases hn <;> first | rfl | simp [Lbl.made] at hmade
  have hNl : N ⊆ lb.names := by
    cases hn <;> intro a ha <;> simp_all [Lbl.names]
  have hNρ : N.map ρ.toEmbedding = N := FinPerm.map_eq_of_fixes fun a ha => hfix a (hNl ha)
  have hρn : NodeOf (ρ • c) lb ∅ N (ρ • c') := by
    have := hn.smul ρ
    rwa [hlb, hNρ, hB, Finset.map_empty] at this
  have hρt : σ'.pool.val (ρ s) = some (ρ • c, ρ • p) := by
    rw [hPool.pool]
    exact FMap.smul_val_of_some ρ ht
  have hsub : Sub (ρ • p) z' := thr_sub hF'.prod hρt
  have hact' : TAct sem (ρ • T₀) (ρ • p) lb (ρ • T₀') (ρ • p') := by
    have := hact.smul H.semEq ρ
    rwa [hlb] at this
  have hpy : Sub p y.prod := thr_sub hInv.prodOk ht
  have hent : ρ (Lbl.ent lb) = Lbl.ent lb := hfix _ (by cases lb <;> simp [Lbl.ent, Lbl.names])
  have hOL := FMap.smul_val_fixed hent y.pool.lk
  have hOT := FMap.smul_val_fixed hent y.pool.th
  obtain ⟨r₀, ph, hr1, hr2, hr3⟩ := hPool.rest
  -- what is shown at the entry, by the kind of the node
  have key : EntOk lb σ'.toTbl ∧ Lbl.ent lb ∉ gh.Pc ∧
      ∀ T'', TAct sem σ'.toTbl (ρ • p) lb T'' (ρ • p') →
        ((σ'.withTbl T'').setThr (ρ s) (ρ • c') (ρ • p')).lk.val (Lbl.ent lb) =
          (match (ρ • y.pool).lk.val (Lbl.ent lb) with
          | some e => if Lbl.ent lb ∈ y.priv ∨ e.2.isHeld = false then some e
            else (σ.withTbl T').lk.val (Lbl.ent lb)
          | none => if Lbl.ent lb ∈ gh.Pc ∨ Lbl.ent lb ∈ y.park.2.2.1.dom then none
            else (σ.withTbl T').lk.val (Lbl.ent lb)) ∧
        ((σ'.withTbl T'').setThr (ρ s) (ρ • c') (ρ • p')).th.val (Lbl.ent lb) =
          (if Lbl.ent lb ∈ (ρ • y.pool).th.dom then
            (if Lbl.ent lb ∈ y.priv ∨ Lbl.ent lb ∈ (σ.withTbl T').th.dom then
              (ρ • y.pool).th.val (Lbl.ent lb) else none)
          else if Lbl.ent lb ∈ gh.Pc ∨ Lbl.ent lb ∈ y.park.2.1.dom then none
            else (σ.withTbl T').th.val (Lbl.ent lb)) ∧
        ∀ a ∈ y.pool.th.dom, a ∉ y.priv → (a ∈ (σ.withTbl T').th.dom ↔ a ∈ σ.th.dom) ∨
          ((y.pool.th.val a).map fun e => e.2.part).getD emp = emp := by
    cases hn with
    | @join a κ pq =>
      cases hact with
      | join _ Q₀ _ h1 h2 h3 =>
      cases hTs with
      | join _ Q _ g1 g2 g3 =>
      simp only [Lbl.ent] at hOL hOT ⊢
      have hapy := hdl_mono hpy (hdl_mem_of_join h1)
      have hnPc := hInv.not_pc (mem_tkn_hdl hapy)
      have hσa : a ∈ σ.th.dom := FMap.mem_dom_of_eq_some g2
      have hnown : a ∉ y.pool.th.dom := by
        intro h
        by_cases hp : a ∈ y.priv
        · exact Finset.disjoint_left.1 hInv.privApart hp (Finset.mem_union_right _ hσa)
        · obtain ⟨-, -, Q', p'', -, h'⟩ := hInv.cpTh a h hp
          rcases h' with h' | h' <;> rw [g2] at h' <;> simp at h'
      have hnown' : a ∉ (ρ • y.pool).th.dom := by
        rw [FMap.mem_dom_iff]
        rintro ⟨e, he⟩
        have : (ρ • y.pool.th).val a = some e := he
        rw [hOT, FMap.not_mem_dom_iff.1 hnown] at this
        simp at this
      have hnpark : a ∉ y.park.2.1.dom := fun h => by
        obtain ⟨-, Q', h'⟩ := hInv.deadTh a h
        rw [g2] at h'
        simp at h'
      have hσ'a : σ'.th.val a = σ.th.val a := by
        rw [hTbl.th a]
        exact rhs_th_eq _ _ _ hnown' hnPc hnpark
      refine ⟨⟨Q, by show σ'.th.val a = _; rw [hσ'a, g2]⟩, hnPc, fun T'' hT'' => ?_⟩
      cases hT'' with
      | join _ Q'' _ k1 k2 k3 =>
      refine ⟨?_, ?_, ?_⟩
      · show σ'.lk.val a = _
        rw [hTbl.lk a]
        rfl
      · have e1 : (a ∈ (ρ • y.pool).th.dom) = False := propext (iff_false_intro hnown')
        simp only [e1, ite_false, ite_false]
        split_ifs <;> simp [Cfg.withTbl, Tbl.thDel, Cfg.setThr]
      · intro b hb _
        left
        have hba : b ≠ a := fun h => hnown (h ▸ hb)
        simp [Cfg.withTbl, Tbl.thDel, FMap.dom_erase, hba]
    | @detach a κ =>
      cases hact with
      | detach _ Q₀ e₀ h1 h2 h3 h4 =>
      cases hTs with
      | detach _ Q e g1 g2 g3 g4 =>
      simp only [Lbl.ent] at hOL hOT ⊢
      have haP := hdl_mem_of_join h1
      have hnPc := hInv.not_pc (mem_tkn_hdl (hdl_mono hpy haP))
      have hσa : a ∈ σ.th.dom := FMap.mem_dom_of_eq_some g3
      have hapriv : a ∉ y.priv := fun hp =>
        Finset.disjoint_left.1 hInv.privApart hp (Finset.mem_union_right _ hσa)
      have hnpark : a ∉ y.park.2.1.dom := fun h => by
        obtain ⟨r₀', hk⟩ := hInv.parkRest
        obtain ⟨E', hpE, hkE⟩ := thr_park_apart hInv.prodOk ht hk
        exact hdl_excl hpE haP (hdl_mono hkE h)
      have hdomρ : a ∈ (ρ • y.pool).th.dom ↔ a ∈ y.pool.th.dom := by
        rw [FMap.mem_dom_iff, FMap.mem_dom_iff]
        constructor
        · rintro ⟨e', he'⟩
          have : (ρ • y.pool.th).val a = some e' := he'
          rw [hOT] at this
          obtain ⟨e'', he'', -⟩ := Option.map_eq_some_iff.1 this
          exact ⟨e'', he''⟩
        · rintro ⟨e', he'⟩
          exact ⟨ρ • e', show (ρ • y.pool.th).val a = _ by rw [hOT, he']; rfl⟩
      have hσ'a : σ'.th.val a = if a ∈ y.pool.th.dom then (ρ • y.pool).th.val a else σ.th.val a := by
        rw [hTbl.th a]
        by_cases ho : a ∈ y.pool.th.dom
        · rw [ite_eq_left (hdomρ.2 ho), ite_eq_left (Or.inr hσa), ite_eq_left ho]
        · rw [ite_eq_right (fun h => ho (hdomρ.1 h)), ite_eq_right (by tauto), ite_eq_right ho]
      refine ⟨?_, hnPc, fun T'' hT'' => ?_⟩
      · show σ'.th.val a ≠ none
        rw [hσ'a]
        split_ifs with ho
        · exact fun h => (FMap.mem_dom_iff.1 (hdomρ.2 ho)).elim fun e' he' => by
            rw [h] at he'; cases he'
        · rw [g3]; simp
      cases hT'' with
      | detach _ Q'' e'' k1 k2 k3 k4 =>
      refine ⟨?_, ?_, ?_⟩
      · show σ'.lk.val a = _
        rw [hTbl.lk a]
        rfl
      · have e2 : (a ∈ y.priv ∨ a ∈ (σ.withTbl (σ.thDel a)).th.dom) = False :=
          propext (iff_false_intro (by simp [Cfg.withTbl, Tbl.thDel, FMap.dom_erase, hapriv]))
        simp only [e2, ite_false]
        split_ifs <;> simp [Cfg.withTbl, Tbl.thDel, Cfg.setThr]
      · intro b hb hbp
        by_cases hba : b = a
        · subst hba
          right
          obtain ⟨e₁, he₁⟩ := FMap.mem_dom_iff.1 hb
          rw [hσ'a, ite_eq_left hb] at k3
          have k3' : (ρ • y.pool.th).val b = some (Q'', e'') := k3
          rw [hOT, he₁] at k3'
          have k5 : ρ • e₁ = (Q'', e'') := Option.some.inj k3'
          rw [he₁]
          show e₁.2.part = emp
          obtain ⟨Q₁, f₁⟩ := e₁
          cases f₁ with
          | running => rfl
          | stopped q =>
            have k6 : ρ • q = emp := by
              have := congrArg Prod.snd k5
              simp only [Prod.smul_snd, ThrE.smul_stopped] at this
              subst this
              exact k4
            show q = emp
            have := congrArg (fun x => ρ⁻¹ • x) k6
            simp only [inv_smul_smul] at this
            rw [this, NomSepAlg.smul_emp]
        · left
          simp [Cfg.withTbl, Tbl.thDel, FMap.dom_erase, hba]
    | newlock => simp [Lbl.made] at hmade
    | @acquire ℓ κ r =>
      cases hact with
      | acquire _ cl₀ _ h1 h2 h3 h4 h5 =>
      cases hTs with
      | acquire _ cl _ g1 g2 g3 g4 g5 =>
      simp only [Lbl.ent] at hOL hOT hent ⊢
      have hℓP := cell_mem_of_join h2
      have hnPc := hInv.not_pc (mem_tkn_cell (cell_mono hpy hℓP))
      have hσℓ : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some g3
      have hc := lk_conds (ρ := ρ) hInv hent hσℓ (fun R r' h hp => by
          have := hInv.cpLk ℓ R r' h hp
          rw [g3] at this; cases this) hnPc (fun h => by
          obtain ⟨-, R, h'⟩ := hInv.deadLk ℓ h
          rw [g3] at h'; cases h')
      have hσ'ℓ : σ'.lk.val ℓ = σ.lk.val ℓ := (hTbl.lk ℓ).trans (rhs_lk_eq _ hc.1 hc.2)
      refine ⟨⟨_, by show σ'.lk.val ℓ = _; rw [hσ'ℓ, g3]⟩, hnPc, fun T'' hT'' => ?_⟩
      cases hT'' with
      | acquire _ cl'' _ k1 k2 k3 k4 k5 =>
      refine ⟨?_, ?_, fun b _ _ => Or.inl Iff.rfl⟩
      · refine Eq.trans ?_ (rhs_lk_eq _ hc.1 hc.2).symm
        rw [hσ'ℓ, g3] at k3
        have e3 : cl''.fml = cl.fml := (Prod.mk.inj (Option.some.inj k3)).1.symm
        simp [Cfg.withTbl, Tbl.lkIns, Cfg.setThr, e3]
      · show σ'.th.val ℓ = _
        rw [hTbl.th ℓ]
        rfl
    | @release ℓ κ r =>
      cases hact with
      | release _ cl₀ _ h1 h2 h3 h4 h5 h6 =>
      cases hTs with
      | release _ cl _ g1 g2 g3 g4 g5 g6 =>
      simp only [Lbl.ent] at hOL hOT hent ⊢
      have hℓP := cell_mem_of_join h2
      have hnPc := hInv.not_pc (mem_tkn_cell (cell_mono hpy hℓP))
      have hσℓ : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some g3
      have hown : y.pool.lk.val ℓ = none := hrel ℓ r rfl
      have hc := lk_conds (ρ := ρ) hInv hent hσℓ (fun R r' h _ => by rw [hown] at h; cases h) hnPc
        (fun h => by
          obtain ⟨R, hR⟩ := hInv.parkLk ℓ h
          obtain ⟨r₀', hk⟩ := hInv.parkRest
          obtain ⟨E', hpE, hkE⟩ := thr_park_apart hInv.prodOk ht hk
          exact cell_full_excl hpE hℓP
            (cell_full_sub (Sub.trans (Sub.of_join_right (join_cell_erase hR)) hkE)))
      have hσ'ℓ : σ'.lk.val ℓ = σ.lk.val ℓ := (hTbl.lk ℓ).trans (rhs_lk_eq _ hc.1 hc.2)
      refine ⟨⟨_, by show σ'.lk.val ℓ = _; rw [hσ'ℓ, g3]⟩, hnPc, fun T'' hT'' => ?_⟩
      cases hT'' with
      | release _ cl'' _ k1 k2 k3 k4 k5 k6 =>
      refine ⟨?_, ?_, fun b _ _ => Or.inl Iff.rfl⟩
      · refine Eq.trans ?_ (rhs_lk_eq _ hc.1 hc.2).symm
        rw [hσ'ℓ, g3] at k3
        have e3 : cl''.fml = cl.fml := (Prod.mk.inj (Option.some.inj k3)).1.symm
        simp [Cfg.withTbl, Tbl.lkIns, Cfg.setThr, e3]
      · show σ'.th.val ℓ = _
        rw [hTbl.th ℓ]
        rfl
    | @destroy ℓ κ r =>
      cases hact with
      | destroy _ R₀ _ h1 h2 h3 =>
      cases hTs with
      | destroy _ R _ g1 g2 g3 =>
      simp only [Lbl.ent] at hOL hOT hent ⊢
      have hℓP := cell_mem_of_join h1
      have hnPc := hInv.not_pc (mem_tkn_cell (cell_mono hpy hℓP))
      have hσℓ : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some g2
      have hc := lk_conds (ρ := ρ) hInv hent hσℓ (fun R' r' h hp => by
          have := hInv.cpLk ℓ R' r' h hp
          rw [g2] at this; cases this) hnPc (fun h => by
          obtain ⟨-, R', h'⟩ := hInv.deadLk ℓ h
          rw [g2] at h'; cases h')
      have hσ'ℓ : σ'.lk.val ℓ = σ.lk.val ℓ := (hTbl.lk ℓ).trans (rhs_lk_eq _ hc.1 hc.2)
      refine ⟨⟨_, by show σ'.lk.val ℓ = _; rw [hσ'ℓ, g2]⟩, hnPc, fun T'' hT'' => ?_⟩
      cases hT'' with
      | destroy _ R'' _ k1 k2 k3 =>
      refine ⟨?_, ?_, fun b _ _ => Or.inl Iff.rfl⟩
      · refine Eq.trans ?_ (rhs_lk_eq _ hc.1 hc.2).symm
        simp [Cfg.withTbl, Tbl.lkDel, Cfg.setThr]
      · show σ'.th.val ℓ = _
        rw [hTbl.th ℓ]
        rfl
  obtain ⟨hE', hnPc, hat⟩ := key
  obtain ⟨T'', hT''⟩ := TAct.retable hact' hρn hmade hE' hF'.agree hF'.good hsub
  obtain ⟨hlkn, hthn, hph⟩ := hat T'' hT''
  refine ⟨_, ρ s, N, Step.of_nodeOf hρt hρn hT'', subset_rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl,
    fun a ha => ?_, fun a ha => ?_⟩
  · show σ'.pool.insert (ρ s) (ρ • c', ρ • p') = (ρ • y.pool.setThr s c' p').pool
    rw [Cfg.smul_setThr, hPool.pool]
    rfl
  · exact hPool.tok
  · exact hPool.out
  · exact ⟨r₀, ph, hr1, phantom_congr hr2 hph, hr3⟩
  · refine BackTbl.update hTbl (Lbl.ent lb) rfl rfl rfl (fun b hb => ?_) (fun b hb => ?_) hlkn hthn
    · exact ⟨(hTs.frame_ent b hb).1, (hT''.frame_ent b hb).1⟩
    · exact ⟨(hTs.frame_ent b hb).2, (hT''.frame_ent b hb).2⟩
  · exact (hTs.frame_ent a fun h => hnPc (h ▸ ha)).1
  · exact (hTs.frame_ent a fun h => hnPc (h ▸ ha)).2

private theorem tgt_stop (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸} {pre : List (𝔸 × 𝔸)}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ' : Cfg 𝔸 S W Fml Y} {gT z' gE g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml} {sn : Finset 𝔸}
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) gE)
    (hF' : FitsAt sem σ' gT z')
    (ht : y.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : y.pool.tok.val s = some Q) (hpQ : p ∈ sem Q) (hstp : stripTok y.priv p = p)
    (hprod : BigJoin (((y.pool.dropThr s).dropTok s).part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      ((y.pool.dropThr s).dropTok s).slots g₁')
    (hmv : Move sem σ g (.node (.stop s p)) σ₁ g₁) (hg : g = y.shown)
    (hg₁ : g₁ = (⟨(y.pool.dropThr s).dropTok s, g₁', y.env, y.wait, y.priv, y.bound, sn, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)).shown)
    (hfix : ∀ a ∈ (Lbl.stop s p : SSA.Pool.Lbl 𝔸 W Fml).names, bdPerm pre a = a) :
    TgtOk M sem (bdPerm pre) gh.Pc σ σ₁
      (⟨(y.pool.dropThr s).dropTok s, g₁', y.env, y.wait, y.priv, y.bound, sn, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ' gT ∅ := by
  set ρ := bdPerm pre with hρ
  obtain ⟨r₀, ph, hr1, hr2, hr3⟩ := hPool.rest
  cases hmv with
  | @node _ _ T' hE _ =>
  cases hE with
  | stop _ Q₁ _ hj hth hact =>
    obtain ⟨hQ, hpriv, hs, hp, hnown', hnPc, hnpark, hσ'th, hσ'pool, hσ'tok⟩ :=
      stop_pre hPool hTbl hInv ht htok (by rw [← hg]; exact runTok_sub ⟨_, hj⟩) hfix
    rw [hQ] at hth hj
    cases hact with
    | stop _ Q₂ _ hth2 _ _ =>
    have hth2' : σ.th.val s = some (Q₂, .running) := hth2
    rw [hth] at hth2'
    cases hth2'
    have hρQ : ρ • Q = Q := by
      have a1 := hF'.agree.runs s Q (by rw [hσ'th]; exact hth)
      have a2 := Cfg.tok_whole hF'.prod hσ'tok
      rw [a1] at a2
      exact (Excl.mk.inj (Option.some.inj a2)).symm
    rw [hρQ] at hσ'tok
    refine ⟨_, s, ∅, Step.stop hσ'pool hσ'tok (by rw [hσ'th]; exact hth) hpQ, subset_rfl,
      ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl, fun a _ => rfl,
      fun a ha => thIns_th_ne fun h => hnPc (h ▸ ha)⟩
    · show σ'.pool.erase s = _
      rw [Cfg.smul_dropTok, Cfg.smul_dropThr, hs, hPool.pool]
      rfl
    · show σ'.tok.erase s = _
      rw [Cfg.smul_dropTok, Cfg.smul_dropThr, hs, hPool.tok]
      rfl
    · show σ'.out = _
      rw [Cfg.smul_dropTok, Cfg.smul_dropThr, hPool.out]
      rfl
    · refine ⟨r₀, ph, hr1, phantom_congr (y := y) hr2 fun a _ _ => Or.inl ?_, hr3⟩
      simp only [Cfg.withTbl, Tbl.thIns, FMap.dom_insert, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun e => e ▸ FMap.mem_dom_of_eq_some hth) id, Or.inr⟩
    · refine BackTbl.update hTbl s rfl rfl rfl (fun b _ => ⟨rfl, rfl⟩)
        (fun b hb => ⟨thIns_th_ne hb, ?_⟩) (hTbl.lk s) ?_
      · show (σ'.th.insert s (Q, .stopped p)).val b = _
        exact FMap.val_insert_of_ne _ hb _
      · rw [rhs_th_eq _ _ _ hnown' hnPc hnpark]
        show (σ'.th.insert s (Q, .stopped p)).val s = (σ.th.insert s (Q, .stopped p)).val s
        simp
  | gone _ Q₁ _ hj hth hq =>
    obtain ⟨hQ, hpriv, hs, hp, hnown', hnPc, hnpark, hσ'th, hσ'pool, hσ'tok⟩ :=
      stop_pre hPool hTbl hInv ht htok (by rw [← hg]; exact runTok_sub ⟨_, hj⟩) hfix
    obtain ⟨Ep, hpE, hEr, hEj⟩ := thr_prod_stop_out hInv.prodOk ht htok
    have hg₁' := BigJoin.func hprod hEj
    have hsem : p ∈ sem (ρ • Q) := hp ▸ H.semEq ρ Q p hpQ
    have hpe : p = emp := part_emp_of_gone (g₁' := g₁') (hg₁' ▸ hEr) (join_comm hpE) hstp hpriv
      (by rw [hg, hg₁] at hj; exact hj)
    subst hpe
    refine ⟨_, s, ∅, Step.stopRest hσ'pool hσ'tok hsem (by rw [hσ'th]; exact hth)
      (join_comm (join_emp _)), subset_rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨hTbl.lk, hTbl.th⟩, rfl, rfl, rfl,
      fun a _ => rfl, fun a _ => rfl⟩
    · show σ'.pool.erase s = _
      rw [Cfg.smul_dropTok, Cfg.smul_dropThr, hs, hPool.pool]
      rfl
    · show σ'.tok.erase s = _
      rw [Cfg.smul_dropTok, Cfg.smul_dropThr, hs, hPool.tok]
      rfl
    · show σ'.out = _
      rw [Cfg.smul_dropTok, Cfg.smul_dropThr, hPool.out]
      rfl
    · exact ⟨r₀, ph, hr1, hr2, hr3⟩
  | node hpl _ => exact absurd hpl (by simp [Lbl.plain])

private theorem tgt_stopRest (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {pre : List (𝔸 × 𝔸)}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ' : Cfg 𝔸 S W Fml Y} {gT z' gE g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p r : Part 𝔸 W Fml} {Q : Fml} {sn : Finset 𝔸}
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) gE)
    (hF' : FitsAt sem σ' gT z')
    (ht : y.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : y.pool.tok.val s = some Q) (hpQ : p ∈ sem Q) (hjy : Join p y.pool.rest r)
    (hprod : BigJoin ((((y.pool.dropThr s).setRest r).dropTok s).part
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)) (((y.pool.dropThr s).setRest r).dropTok s).slots g₁')
    (hmv : Move sem σ g (.node (.stop s p)) σ₁ g₁) (hg : g = y.shown)
    (hg₁ : g₁ = (⟨((y.pool.dropThr s).setRest r).dropTok s, g₁', y.env, y.wait, y.priv, y.bound, sn,
        y.park⟩ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)).shown)
    (hfix : ∀ a ∈ (Lbl.stop s p : SSA.Pool.Lbl 𝔸 W Fml).names, bdPerm pre a = a) :
    TgtOk M sem (bdPerm pre) gh.Pc σ σ₁
      (⟨((y.pool.dropThr s).setRest r).dropTok s, g₁', y.env, y.wait, y.priv, y.bound, sn, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ' gT ∅ := by
  set ρ := bdPerm pre with hρ
  obtain ⟨r₀, ph, hr1, hr2, hr3⟩ := hPool.rest
  cases hmv with
  | @node _ _ T' hE _ =>
  cases hE with
  | stop _ Q₁ _ hj hth hact =>
    obtain ⟨hQ, hpriv, hs, hp, hnown', hnPc, hnpark, hσ'th, hσ'pool, hσ'tok⟩ :=
      stop_pre hPool hTbl hInv ht htok (by rw [← hg]; exact runTok_sub ⟨_, hj⟩) hfix
    rw [hQ] at hth hj
    cases hact with
    | stop _ Q₂ _ hth2 _ hj2 =>
    have hth2' : σ.th.val s = some (Q₂, .running) := hth2
    rw [hth] at hth2'
    cases hth2'
    -- the part is empty
    obtain ⟨r', hr', hEj⟩ := thr_prod_stopRest hInv.prodOk ht htok
    obtain rfl : r' = r := join_func hr' hjy
    have hg₁' := BigJoin.func hprod hEj
    have hpe : p = emp := part_emp_of_stop (g₁' := g₁')
      (hg₁' ▸ join_runTok_erase (Cfg.tok_whole hInv.prodOk htok)) hpriv
      (by rw [hg₁] at hj2; exact join_comm hj2) (by rw [hg] at hj; exact hj)
    subst hpe
    obtain rfl : r' = y.pool.rest := join_func hjy (join_comm (join_emp _))
    have hρQ : ρ • Q = Q := by
      have a1 := hF'.agree.runs s Q (by rw [hσ'th]; exact hth)
      have a2 := Cfg.tok_whole hF'.prod hσ'tok
      rw [a1] at a2
      exact (Excl.mk.inj (Option.some.inj a2)).symm
    rw [hρQ] at hσ'tok
    refine ⟨_, s, ∅, Step.stop hσ'pool hσ'tok (by rw [hσ'th]; exact hth) hpQ, subset_rfl,
      ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl, fun a _ => rfl,
      fun a ha => thIns_th_ne fun h => hnPc (h ▸ ha)⟩
    · show σ'.pool.erase s = _
      rw [Cfg.smul_dropTok, Cfg.smul_setRest, Cfg.smul_dropThr, hs, hPool.pool]
      rfl
    · show σ'.tok.erase s = _
      rw [Cfg.smul_dropTok, Cfg.smul_setRest, Cfg.smul_dropThr, hs, hPool.tok]
      rfl
    · show σ'.out = _
      rw [Cfg.smul_dropTok, Cfg.smul_setRest, Cfg.smul_dropThr, hPool.out]
      rfl
    · refine ⟨r₀, ph, hr1, phantom_congr (y := y) hr2 fun a _ _ => Or.inl ?_, hr3⟩
      simp only [Cfg.withTbl, Tbl.thIns, FMap.dom_insert, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun e => e ▸ FMap.mem_dom_of_eq_some hth) id, Or.inr⟩
    · refine BackTbl.update hTbl s rfl rfl rfl (fun b _ => ⟨rfl, rfl⟩)
        (fun b hb => ⟨thIns_th_ne hb, ?_⟩) (hTbl.lk s) ?_
      · show (σ'.th.insert s (Q, .stopped emp)).val b = _
        exact FMap.val_insert_of_ne _ hb _
      · rw [rhs_th_eq _ _ _ hnown' hnPc hnpark]
        show (σ'.th.insert s (Q, .stopped emp)).val s = (σ.th.insert s (Q, .stopped emp)).val s
        simp
  | gone _ Q₁ _ hj hth hq =>
    obtain ⟨hQ, hpriv, hs, hp, hnown', hnPc, hnpark, hσ'th, hσ'pool, hσ'tok⟩ :=
      stop_pre hPool hTbl hInv ht htok (by rw [← hg]; exact runTok_sub ⟨_, hj⟩) hfix
    have hsem : p ∈ sem (ρ • Q) := hp ▸ H.semEq ρ Q p hpQ
    obtain ⟨rt, hrt, -⟩ := thr_prod_stopRest hF'.prod hσ'pool hσ'tok
    obtain ⟨hf, hf1, hf2⟩ := join_assoc' hjy hr1
    have hf1' : Join p (ρ • r₀) (ρ • hf) := by
      have := NomSepAlg.join_smul ρ hf1
      rwa [hp] at this
    obtain ⟨X, hX1, hX2⟩ := join_assoc' hrt hr3
    obtain rfl : X = ρ • hf := join_func hX1 hf1'
    refine ⟨_, s, ∅, Step.stopRest hσ'pool hσ'tok hsem (by rw [hσ'th]; exact hth) hrt, subset_rfl,
      ⟨?_, ?_, ?_, ?_⟩, ⟨hTbl.lk, hTbl.th⟩, rfl, rfl, rfl, fun a _ => rfl, fun a _ => rfl⟩
    · show σ'.pool.erase s = _
      rw [Cfg.smul_dropTok, Cfg.smul_setRest, Cfg.smul_dropThr, hs, hPool.pool]
      rfl
    · show σ'.tok.erase s = _
      rw [Cfg.smul_dropTok, Cfg.smul_setRest, Cfg.smul_dropThr, hs, hPool.tok]
      rfl
    · show σ'.out = _
      rw [Cfg.smul_dropTok, Cfg.smul_setRest, Cfg.smul_dropThr, hPool.out]
      rfl
    · exact ⟨hf, ph, hf2, hr2, hX2⟩
  | node hpl _ => exact absurd hpl (by simp [Lbl.plain])

theorem proof_back_thr_out_node (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hbs : BStep M sem y.pool s B N l₀ σ₂') (hmade : l₀.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → y.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀ = .node (.stop a p) → stripTok y.priv p = p)
    (hprod : BigJoin (σ₂'.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)) σ₂'.slots g₁')
    (hhid : Disjoint l.names y.env.free)
    (hzD : supp z.1 ⊆ D)
    (hg : l.given = ∅ → g = y.shown ∧ g₁ = (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound,
      y.seen ∪ B ∪ l.names, y.park⟩ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)).shown)
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    BackRestAt M sem E fz own G bs gh D σ g z y B N l false σ₁ g₁
      (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound, y.seen ∪ B ∪ l.names, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) := by
  intro D' σ' x' hT hInv hDσ hDy hfit hw hw₁ hmv hfits₁ hBd hout hout₁ hpr hg2 hg₁2 hNs hHeap₁ hInv₁
  obtain ⟨pre, hbs', hP, hPool, hTbl, hLib, -, hD', z', hF'⟩ := hT
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
  obtain rfl : pre₁ = pre := List.append_cancel_right (hbs₁.symm.trans hbs')
  have hzU := back_tgt_supp H.w1 hbs' hP hPool hTbl hLib hInv hout hfit hzD hDy hF'
  have hTg : TgtOk M sem (bdPerm pre₁) gh.Pc σ σ₁
      (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound, y.seen ∪ B ∪ l.names, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') N := by
    cases hbs with
    | base h => exact absurd h (hnb _ _ _ _)
    | fork => simp [MvLbl.made, Lbl.made] at hmade
    | stop ht htok hpQ =>
      cases hl
      have hg' := hg (by simp [MvLbl.given, Lbl.given])
      exact tgt_stop H hPool hTbl hInv hF' ht htok hpQ (hstp _ _ rfl) hprod hmv hg'.1 hg'.2
        fun a ha => hP₁.fix (by simp [MvLbl.names, ha]) (Finset.disjoint_left.1 hw₁ ha)
    | stopRest ht htok hpQ hj =>
      cases hl
      have hg' := hg (by simp [MvLbl.given, Lbl.given])
      exact tgt_stopRest H hPool hTbl hInv hF' ht htok hpQ hj hprod hmv hg'.1 hg'.2
        fun a ha => hP₁.fix (by simp [MvLbl.names, ha]) (Finset.disjoint_left.1 hw₁ ha)
    | ret ht =>
      cases hl
      exact tgt_ret hPool hTbl ht hmv
    | node ht hn hact =>
      cases hl
      exact tgt_node H hPool hTbl hInv hF' ht hn hact hmade (fun ℓ r h => hrel ℓ r (by rw [h]))
        hmv fun a ha => hP₁.fix (by simp [MvLbl.names, ha]) (Finset.disjoint_left.1 hw₁ ha)
  obtain ⟨D'', σ'', x'', h1, h2⟩ := back_finish H hbs₁ hP₁ hLib hInv₁ hD' hF' hzD hNs hzU hTg
  exact ⟨D'', σ'', x'', h1, fun _ => h2, fun h => absurd h (by simp)⟩

end

end SSA.V292a0645.SC.Pool
