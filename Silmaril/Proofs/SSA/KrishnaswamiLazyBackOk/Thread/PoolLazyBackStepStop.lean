module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStepStop.lean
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

private theorem stripTok_join {P : Finset 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    Join (stripTok P a) (stripTok P b) (stripTok P c) := by
  obtain ⟨h0, h1, h2, h3⟩ := part_join_iff.1 h
  exact part_join_iff.2 ⟨h0, FMap.join_without h1 P, FMap.join_without h2 P, FMap.join_without h3 P⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem stripTok_eq_of_disjoint {P : Finset 𝔸} {p : Part 𝔸 W Fml} (h : Disjoint (tkn p) P) :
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

omit [NomSepAlg 𝔸 W] in
private theorem tkn_subset_supp_snd (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p.2 := by
  have e1 : supp (𝔸 := 𝔸) p.2 = supp p.2.1 ∪ supp p.2.2 := supp_prod p.2.1 p.2.2
  have e2 : supp (𝔸 := 𝔸) p.2.2 = supp p.2.2.1 ∪ supp p.2.2.2 := supp_prod p.2.2.1 p.2.2.2
  unfold tkn
  rw [e1, e2]
  refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
  · exact (FMap.dom_subset_supp _).trans Finset.subset_union_left
  · exact (FMap.dom_subset_supp _).trans (Finset.subset_union_left.trans Finset.subset_union_right)
  · exact (FMap.dom_subset_supp _).trans (Finset.subset_union_right.trans Finset.subset_union_right)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem stripTok_erase_run {P : Finset 𝔸} {t : 𝔸} (ht : t ∈ P) (g : Part 𝔸 W Fml) :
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
private theorem stripTok_run_of {P : Finset 𝔸} {t : 𝔸} (ht : t ∉ P) (g : Part 𝔸 W Fml) :
    (stripTok P g).2.2.2.val t = g.2.2.2.val t := by
  show (if t ∈ P then none else g.2.2.2.val t) = _
  rw [ite_eq_right ht]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem old_tok_none {Q₀ : Type u} {σ : Cfg 𝔸 S W Fml Z}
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
      rw [stripTok_run_of h1]; exact a1
    have a3 := Cfg.env_whole hprod a2
    have a4 : g.2.2.2.val t = some ⟨Q'⟩ := by
      have e : g.2.2.2 = x.shown.2.2.2 := congrArg (fun u => u.2.2) hg
      rw [e]
      show (stripTok x.priv x.prod).2.2.2.val t = _
      rw [stripTok_run_of h2]; exact a3
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hfit.prod
    obtain ⟨R', -, hR'⟩ := hR.take
      (Finset.mem_erase.2 ⟨by simp, Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htok)⟩)
    rw [Cfg.part_tok_of htok] at hR'
    have a5 : R.2.2.2.val t = some ⟨Q⟩ := runTok_sub ⟨R', join_comm hR'⟩
    exact Finset.disjoint_left.1 (FMap.join_excl_disjoint (part_join_iff.1 hgR).2.2.2)
      (FMap.mem_dom_of_eq_some a4) (FMap.mem_dom_of_eq_some a5)

omit [Infinite 𝔸] in
private theorem orElse_erase_map {α β : Type u} {m' mo : FMap 𝔸 β} {ms : FMap 𝔸 α} {f : α → β}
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
private theorem orElse_erase {β : Type u} {m' mo ms : FMap 𝔸 β} {t : 𝔸}
    (h : ∀ a, m'.val a = (mo.val a).orElse fun _ => ms.val a) (ht : mo.val t = none) :
    ∀ a, (m'.erase t).val a = (mo.val a).orElse fun _ => (ms.erase t).val a := by
  intro a
  by_cases hat : a = t
  · subst hat
    rw [FMap.val_erase_self, FMap.val_erase_self, ht]
    rfl
  · rw [FMap.val_erase_of_ne _ hat, FMap.val_erase_of_ne _ hat]
    exact h a

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem stripTok_runTok {P : Finset 𝔸} {t : 𝔸} (ht : t ∉ P) (Q : Fml) :
    stripTok P (runTok W t Q) = runTok W t Q :=
  stripTok_eq_of_disjoint (Finset.disjoint_left.2 fun a ha haP => by
    simp only [tkn, runTok, FMap.dom_empty, FMap.dom_single, Finset.empty_union,
      Finset.mem_singleton] at ha
    exact ht (ha ▸ haP))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem Cfg.prod_stop_own {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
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
private theorem Cfg.prod_stopRest {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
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
private theorem Cfg.prod_stop_out {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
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
private theorem fits_stop_tgt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {gs g₁ gs'' z p : Part 𝔸 W Fml} {t : 𝔸}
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
private theorem fits_gone_tgt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {gs gs'' z : Part 𝔸 W Fml} {t : 𝔸}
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

private theorem back_step_stop_x (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hstop : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (hpriv' : Disjoint x.env.priv σ.pool.dom)
    (hT' : LzBackT M sem E fz bs gh D σ g x D' σ' x')
    (hI : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
      (E.part x.env.env))
    (hDq : Supports (↑D : Set 𝔸) x) (hg2' : g.2 = x.shown.2) (hzD : supp z.1 ⊆ D)
    (hfit : FitsAt sem σ g z) (hst : Step M sem σ g t B N σ₁) (hout : σ.out = FMap.empty)
    (hDσ : Supports (↑D : Set 𝔸) σ) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBackT M sem E fz bs (gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) σ₁ g x D'' σ'' x'' := by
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
      have hcD : (bdPerm pre)⁻¹ n ∈ D := hI.seenD hc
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
      have hfits : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part
          ⟨((x'.pool.withTbl (x'.pool.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
            x'.priv ∪ ∅⟩) := by
        show Fits sem σ' (stripTok _ _)
        rw [hpart]
        exact ⟨z', hF'⟩
      have hmv : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') false
          (D' ∪ ∅ ∪ supp z'.1, σ',
            ⟨((x'.pool.withTbl (x'.pool.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t,
              (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
              x'.priv ∪ ∅⟩) :=
        EMove.mk hF' (Or.inl ⟨hlb, fun h => absurd h (by simp)⟩)
          (Move.quiet (congrArg Prod.snd hpart)) hfits (by simp)
      refine ⟨_, _, _, Sys.Reach.move hmv, pre, hbs, hP,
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
      have hmv : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') false
          (D' ∪ ∅ ∪ supp z'.1, σ'.withTbl (σ'.toTbl.thIns t (Q, .stopped p)),
            ⟨(x'.pool.dropThr t).dropTok t, (Eg.1, Eg.2.1, Eg.2.2.1, Eg.2.2.2.erase t), x'.env,
              x'.free \ ∅, x'.priv⟩) :=
        EMove.mk hF' (Or.inl ⟨hlb, fun h => absurd h (by simp)⟩)
          (Move.node hact (Finset.disjoint_empty_left _)) hfits (by simp)
      refine ⟨_, _, _, Sys.Reach.move hmv, pre, hbs, hP,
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
      have hfits : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part
          ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
            x'.priv ∪ ∅⟩) := by
        show Fits sem σ' (stripTok _ _)
        rw [hpart]
        exact ⟨z', hF'⟩
      have hmv : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') false
          (D' ∪ ∅ ∪ supp z'.1, σ',
            ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
              (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env, x'.free \ ∅,
              x'.priv ∪ ∅⟩) :=
        EMove.mk hF' (Or.inl ⟨hlb, fun h => absurd h (by simp)⟩)
          (Move.quiet (congrArg Prod.snd hpart)) hfits (by simp)
      refine ⟨_, _, _, Sys.Reach.move hmv, pre, hbs, hP,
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
      have hfits : Fits sem (σ'.withTbl σ'.toTbl) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part
          ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
            (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env,
            x'.free \ ∅, x'.priv⟩) := fits_gone_tgt hF' hσ'th h1
      have hmv : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') false
          (D' ∪ ∅ ∪ supp z'.1, σ'.withTbl σ'.toTbl,
            ⟨((x'.pool.dropThr t).setRest r'').dropTok t,
              (x'.prod.1, x'.prod.2.1, x'.prod.2.2.1, x'.prod.2.2.2.erase t), x'.env,
              x'.free \ ∅, x'.priv⟩) :=
        EMove.mk hF' (Or.inl ⟨hlb, fun h => absurd h (by simp)⟩)
          (Move.node hact (Finset.disjoint_empty_left _)) hfits (by simp)
      refine ⟨_, _, _, Sys.Reach.move hmv, pre, hbs, hP,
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
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml}
    (hstop : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    BackStepAt M sem E fz own G Rs bs gh D σ q z t B N σ₁ := by
  intro D' σ' x' hT hInv hK hSh hfit hst _ _ hout _ _ _
  exact back_step_stop_x H hstop hInv.libPrivThr hT hInv
    (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state) hSh
    (Known.supp_whole hK hfit) hfit hst hout hK.pool

end

end SSA.V292a0645.SC.Pool
