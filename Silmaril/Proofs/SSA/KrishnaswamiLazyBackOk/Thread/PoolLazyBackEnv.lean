module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackEnv.lean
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

omit [Infinite 𝔸] in
private theorem FMap.without_insert {β : Type*} (m : FMap 𝔸 β) {P : Finset 𝔸} {a : 𝔸} (ha : a ∈ P)
    (b : β) : (m.insert a b).without P = m.without P := by
  refine FMap.ext_val (funext fun x => ?_)
  simp only [FMap.without]
  by_cases hx : x ∈ P
  · simp [hx]
  · have : x ≠ a := fun e => hx (e ▸ ha)
    simp [hx, FMap.val_insert_of_ne _ this]

private theorem stripTok_eq_of_join {y u z : Part 𝔸 W Fml} {A : Finset 𝔸} (h : Join y u z)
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

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem stripTok_mono {y z : Part 𝔸 W Fml} {A P : Finset 𝔸} (h : stripTok A y = stripTok A z)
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

private theorem _root_.SSA.Pool.TAct.val_ne {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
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

private theorem _root_.SSA.Pool.TAct.lift {T T₂ T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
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

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem tkn_hdl (a : 𝔸) (Q : Fml) : tkn (hdl W a Q) ⊆ {a} := by
  intro x hx
  simp [tkn, hdl] at hx
  simp [hx]

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem tkn_cell (ℓ : 𝔸) (c : LCell Fml) : tkn (cell W ℓ c) ⊆ {ℓ} := by
  intro x hx
  simp [tkn, cell] at hx
  simp [hx]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.TAct.prodAt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml}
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
    · exact (stripTok_eq_of_join (join_hdl_of_not_mem Q hz') rfl (tkn_hdl a Q)).symm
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
    refine ⟨_, ?_, stripTok_eq_of_join (join_hdl_erase hz') rfl (tkn_hdl a Q), rfl⟩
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
    refine ⟨_, ?_, stripTok_eq_of_join (join_hdl_erase hz') rfl (tkn_hdl a Q), rfl⟩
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
    refine ⟨_, ?_, (stripTok_eq_of_join (join_cell_of_not_mem (LCell.full false R) hz') rfl
      (tkn_cell ℓ _)).symm, rfl⟩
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
      rw [FMap.without_insert _ (Finset.mem_singleton_self ℓ)]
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
      rw [FMap.without_insert _ (Finset.mem_singleton_self ℓ)]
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
    refine ⟨_, ?_, stripTok_eq_of_join (join_cell_erase hz') rfl (tkn_cell ℓ _), rfl⟩
    rw [Cfg.part_lkDel, Cfg.slots_lkDel]
    exact BigJoin.del2 emp hi (hil ℓ) he hxe

private theorem Cfg.fresh_of_supports {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) σ) {m : 𝔸} (hm : m ∉ D) :
    m ∉ σ.pool.dom ∧ m ∉ σ.out.dom ∧ m ∉ σ.tok.dom ∧ σ.lk.val m = none ∧
      σ.th.val m = none := by
  obtain ⟨hT, hp, ho, -, ht⟩ := Cfg.supports_iff.1 h
  obtain ⟨hl, hh⟩ := Tbl.supports_iff.1 hT
  exact ⟨fun e => hm (FMap.dom_subset_of_supports hp e), fun e => hm (FMap.dom_subset_of_supports ho e),
    fun e => hm (FMap.dom_subset_of_supports ht e),
    FMap.not_mem_dom_iff.1 fun e => hm (FMap.dom_subset_of_supports hl e),
    FMap.not_mem_dom_iff.1 fun e => hm (FMap.dom_subset_of_supports hh e)⟩

private def CellFree (n : 𝔸) (y : Part 𝔸 W Fml) : Prop := ∀ c, y.2.2.1.val n = some c → c.held = false

private theorem CellFree.join {n : 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c) (ha : CellFree n a)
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

private theorem CellFree.emp (n : 𝔸) : CellFree n (emp : Part 𝔸 W Fml) := by
  intro c hc
  rw [part_emp] at hc
  exact absurd hc (by simp)

private theorem CellFree.bigJoin {ι : Type*} [DecidableEq ι] {n : 𝔸} {f : ι → Part 𝔸 W Fml}
    {s : Finset ι} {w : Part 𝔸 W Fml} (h : BigJoin f s w) (hf : ∀ i ∈ s, CellFree n (f i)) :
    CellFree n w := by
  induction h with
  | empty => exact CellFree.emp n
  | @insert i s r x hi _ hj ih =>
    exact CellFree.join hj (hf i (Finset.mem_insert_self i s))
      (ih fun j hjs => hf j (Finset.mem_insert_of_mem hjs))

private theorem CellFree.of_sub_none {n : 𝔸} {y w : Part 𝔸 W Fml} (h : Sub y w)
    (hw : w.2.2.1.val n = none) : CellFree n y := by
  obtain ⟨r, hr⟩ := h
  intro c hc
  have hj := cells_at hr n
  rw [hc, hw] at hj
  cases hrn : r.2.2.1.val n with
  | none => rw [hrn] at hj; exact absurd hj (by simp [OJoin])
  | some _ => rw [hrn] at hj; exact hj.elim

private theorem CellFree.of_sub {n : 𝔸} {y w : Part 𝔸 W Fml} (h : Sub y w) (hw : CellFree n w) :
    CellFree n y := by
  obtain ⟨r, hr⟩ := h
  intro c hc
  cases hw' : w.2.2.1.val n with
  | none => exact CellFree.of_sub_none ⟨r, hr⟩ hw' c hc
  | some cw =>
    have hj := cells_at hr n
    rw [hc, hw'] at hj
    exact held_false_of_ojoin (OJoin.comm hj) (hw cw hw')

private theorem sub_of_slot {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {w : Part 𝔸 W Fml} {i : ι} (h : BigJoin f s w) (hi : i ∈ s) : Sub (f i) w := by
  obtain ⟨r, -, hr⟩ := h.take hi
  exact Sub.of_join_left hr

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem tkn_runTok (a : 𝔸) (Q : Fml) : tkn (runTok W a Q) ⊆ {a} := by
  intro x hx
  simp [tkn, runTok] at hx
  simp [hx]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem stripTok_union_fresh {g : Part 𝔸 W Fml} {P B : Finset 𝔸} (h : Disjoint (tkn g) B) :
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

private theorem held_of_ojoin {c : LCell Fml} {y z : Option (LCell Fml)} (h : OJoin (some c) y z)
    (hc : c.held = true) : ∃ c', z = some c' ∧ c'.held = true := by
  cases y with
  | none => exact ⟨c, (OJoin.none_right_iff.1 h), hc⟩
  | some b =>
    obtain ⟨c', hj, e⟩ := OJoin.some_some_iff.1 h
    obtain ⟨-, -, -, -, h5⟩ := LCell.cjoin_iff.1 hj
    exact ⟨c', e, by rw [h5, hc, Bool.true_or]⟩

private theorem held_clash {c c' : LCell Fml} {z : Option (LCell Fml)} (h : OJoin (some c) (some c') z)
    (hc : c.held = true) (hc' : c'.held = true) : False := by
  obtain ⟨d, hj, -⟩ := OJoin.some_some_iff.1 h
  obtain ⟨-, -, -, h4, -⟩ := LCell.cjoin_iff.1 hj
  exact h4 ⟨hc, hc'⟩

private structure Mrg (fz : Z → Y) (σ₂ : Cfg 𝔸 S W Fml Y) (σ : Cfg 𝔸 S W Fml Z) (Pc : Finset 𝔸)
    (X : Cfg 𝔸 S W Fml Y) : Prop where
  /-- the threads -/
  pool : ∀ a, X.pool.val a = (σ₂.pool.val a).orElse fun _ =>
    (σ.pool.val a).map fun e => (Tree.bind e.1 fun z => Tree.ret (fz z), e.2)
  /-- the run tokens -/
  tok : ∀ a, X.tok.val a = (σ₂.tok.val a).orElse fun _ => σ.tok.val a
  /-- the outbox -/
  out : X.out = σ₂.out
  /-- the rest slots -/
  rest : Join σ₂.rest σ.rest X.rest
  /-- the locks -/
  lk : ∀ ℓ, X.lk.val ℓ = if ℓ ∈ Pc then σ.lk.val ℓ else σ₂.lk.val ℓ
  /-- the entries of threads -/
  th : ∀ a, X.th.val a = if a ∈ Pc then σ.th.val a else σ₂.th.val a

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem _root_.SSA.V35c1ddb8.SC.Pool.BackLib.mrg {Q : Type u} {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {o : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml} {x' : LibSt 𝔸 S W Fml Y Q}
    (h : BackLib fz U Pc D σ o gE x') : Mrg fz o.pool σ Pc x'.pool :=
  ⟨h.pool, h.tok, h.out, h.rest, h.lk, h.th⟩

private theorem Mrg.supports_pool (hfz : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z)
    {Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {σ₂ : Cfg 𝔸 S W Fml Y} {X : Cfg 𝔸 S W Fml Y}
    (hL : Mrg fz σ₂ σ Pc X)
    (ho : Supports (↑D : Set 𝔸) σ₂) (hσ : Supports (↑D : Set 𝔸) σ) (hPc : Pc ⊆ D) :
    Supports (↑D : Set 𝔸) X := by
  intro π hπ
  have ho' := ho π hπ
  have hσ' := hσ π hπ
  have hPcπ : ∀ a, π a ∈ Pc ↔ a ∈ Pc := by
    intro a
    constructor
    · intro h
      have e : π (π a) = π a := hπ _ (Finset.mem_coe.2 (hPc h))
      rw [π.injective e] at h
      exact h
    · intro h
      rw [hπ a (Finset.mem_coe.2 (hPc h))]
      exact h
  have hoP : π • σ₂.pool = σ₂.pool := congrArg Cfg.pool ho'
  have hoT : π • σ₂.tok = σ₂.tok := congrArg Cfg.tok ho'
  have hoO : π • σ₂.out = σ₂.out := congrArg Cfg.out ho'
  have hoR : π • σ₂.rest = σ₂.rest := congrArg Cfg.rest ho'
  have hoL : π • σ₂.lk = σ₂.lk := congrArg (fun σ => σ.lk) ho'
  have hoH : π • σ₂.th = σ₂.th := congrArg (fun σ => σ.th) ho'
  have hsP : π • σ.pool = σ.pool := congrArg Cfg.pool hσ'
  have hsT : π • σ.tok = σ.tok := congrArg Cfg.tok hσ'
  have hsR : π • σ.rest = σ.rest := congrArg Cfg.rest hσ'
  have hsL : π • σ.lk = σ.lk := congrArg (fun σ => σ.lk) hσ'
  have hsH : π • σ.th = σ.th := congrArg (fun σ => σ.th) hσ'
  have eL : π • X.lk = X.lk := by
    refine FMap.smul_eq_of_apply fun a => ?_
    rw [hL.lk, hL.lk, FMap.val_apply_of_fix hsL, FMap.val_apply_of_fix hoL]
    by_cases ha : a ∈ Pc <;> simp [ha, hPcπ]
  have eH : π • X.th = X.th := by
    refine FMap.smul_eq_of_apply fun a => ?_
    rw [hL.th, hL.th, FMap.val_apply_of_fix hsH, FMap.val_apply_of_fix hoH]
    by_cases ha : a ∈ Pc <;> simp [ha, hPcπ]
  have eP : π • X.pool = X.pool := by
    refine FMap.smul_eq_of_apply fun a => ?_
    rw [hL.pool, hL.pool, FMap.val_apply_of_fix hsP, FMap.val_apply_of_fix hoP]
    cases σ₂.pool.val a with
    | some e => rfl
    | none =>
      cases σ.pool.val a with
      | none => rfl
      | some e =>
        show some _ = some _
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_bind_fz hfz]
  have eT : π • X.tok = X.tok := by
    refine FMap.smul_eq_of_apply fun a => ?_
    rw [hL.tok, hL.tok, FMap.val_apply_of_fix hsT, FMap.val_apply_of_fix hoT]
    cases σ₂.tok.val a with
    | some e => rfl
    | none => rfl
  have eO : π • X.out = X.out := by
    rw [hL.out, hoO]
  have eR : π • X.rest = X.rest := by
    have h1 := NomSepAlg.join_smul π hL.rest
    rw [hoR, hsR] at h1
    exact join_func h1 hL.rest
  show (⟨π • X.toTbl, π • X.pool, π • X.tok, π • X.out,
    π • X.rest⟩ : Cfg 𝔸 S W Fml Y) = X
  rw [eP, eT, eO, eR]
  show (⟨⟨π • X.lk, π • X.th⟩, X.pool, X.tok, X.out,
    X.rest⟩ : Cfg 𝔸 S W Fml Y) = X
  rw [eL, eH]

omit [Infinite 𝔸] in
private theorem orElse_insert_fst {β : Type u} {m' mo : FMap 𝔸 β} {k : 𝔸 → Option β}
    (h : ∀ a, m'.val a = (mo.val a).orElse fun _ => k a) (t : 𝔸) (v : β) :
    ∀ a, (m'.insert t v).val a = ((mo.insert t v).val a).orElse fun _ => k a := by
  intro a
  by_cases hat : a = t
  · subst hat
    rw [FMap.val_insert_self, FMap.val_insert_self]
    rfl
  · rw [FMap.val_insert_of_ne _ hat, FMap.val_insert_of_ne _ hat]
    exact h a

omit [Infinite 𝔸] in
private theorem orElse_erase_fst {β : Type u} {m' mo : FMap 𝔸 β} {k : 𝔸 → Option β}
    (h : ∀ a, m'.val a = (mo.val a).orElse fun _ => k a) {t : 𝔸} (ht : k t = none) :
    ∀ a, (m'.erase t).val a = ((mo.erase t).val a).orElse fun _ => k a := by
  intro a
  by_cases hat : a = t
  · subst hat
    rw [FMap.val_erase_self, FMap.val_erase_self, ht]
    rfl
  · rw [FMap.val_erase_of_ne _ hat, FMap.val_erase_of_ne _ hat]
    exact h a

private theorem _root_.SSA.Pool.TAct.ent_mem_or {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : (Lbl.ent l) ∈ T.lk.dom ∪ T.th.dom ∨ (Lbl.ent l) ∈ l.made := by
  cases h with
  | fork a Q ha hj => exact Or.inr (by simp [Lbl.made, Lbl.ent])
  | newlock ℓ R pR hP hl hpR hj hj' => exact Or.inr (by simp [Lbl.made, Lbl.ent])
  | stop a Q pq ha => exact Or.inl (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha))
  | join a Q pq hj ha => exact Or.inl (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha))
  | detach a Q e hj hQ ha => exact Or.inl (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha))
  | acquire ℓ cl r hh hj hl => exact Or.inl (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl))
  | release ℓ cl pR hh hj hl => exact Or.inl (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl))
  | destroy ℓ R r hj hl => exact Or.inl (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl))

private def FreshIn (σ₂ : Cfg 𝔸 S W Fml Y) (σ : Cfg 𝔸 S W Fml Z) (Pc : Finset 𝔸) (X : Cfg 𝔸 S W Fml Y)
    (zX : Part 𝔸 W Fml) (a : 𝔸) : Prop :=
  a ∉ X.pool.dom ∧ a ∉ X.out.dom ∧ a ∉ X.tok.dom ∧ X.lk.val a = none ∧ X.th.val a = none ∧
    a ∉ tkn zX ∧ a ∉ Pc ∧ σ.pool.val a = none ∧ σ.tok.val a = none ∧ σ₂.lk.val a = none ∧
    σ₂.th.val a = none

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem own_lift_tact {σ₂ : Cfg 𝔸 S W Fml Y} {σ : Cfg 𝔸 S W Fml Z} {X : Cfg 𝔸 S W Fml Y}
    {gE zX : Part 𝔸 W Fml} {Pc Pall : Finset 𝔸} {s : 𝔸} {B N : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml}
    (hs : σ₂.pool.val s = some (c, p)) (hn : NodeOf c l B N c')
    (hact : TAct sem σ₂.toTbl p l T' p')
    (hM : Mrg fz σ₂ σ Pc X) (hX : BigJoin (X.part gE) X.slots zX)
    (hPc : Disjoint Pc (σ₂.lk.dom ∪ σ₂.th.dom)) (hdom : σ₂.lk.dom ∪ σ₂.th.dom ⊆ Pall)
    (hfr : ∀ a ∈ B, FreshIn σ₂ σ Pc X zX a)
    (hacq : ∀ ℓ r, l = .acquire ℓ r → CellFree ℓ zX) :
    ∃ (X' : Cfg 𝔸 S W Fml Y) (gX : Part 𝔸 W Fml), Step M sem X gE s B N X' ∧
      BigJoin (X'.part gE) X'.slots gX ∧ stripTok (Pall ∪ B) gX = stripTok Pall zX ∧
      Mrg fz ((σ₂.withTbl T').setThr s c' p') σ Pc X' := by
  have hmB : l.made = B := by cases hn <;> rfl
  have hent : (Lbl.ent l) ∈ Pall ∪ B ∧ (Lbl.ent l) ∉ Pc := by
    rcases hact.ent_mem_or with h | h
    · exact ⟨Finset.mem_union_left _ (hdom h), fun h' => Finset.disjoint_left.1 hPc h' h⟩
    · rw [hmB] at h
      exact ⟨Finset.mem_union_right _ h, (hfr _ h).2.2.2.2.2.2.1⟩
  have hlk : X.lk.val (Lbl.ent l) = σ₂.lk.val (Lbl.ent l) := by rw [hM.lk, ite_eq_right hent.2]
  have hth : X.th.val (Lbl.ent l) = σ₂.th.val (Lbl.ent l) := by rw [hM.th, ite_eq_right hent.2]
  obtain ⟨T₂, hact₂, hT₂l, hT₂t⟩ := hact.lift (T₂ := X.toTbl) hlk hth
  have hsX : X.pool.val s = some (c, p) := by rw [hM.pool, hs]; rfl
  have hst₂ : Step M sem X gE s B N ((X.withTbl T₂).setThr s c' p') :=
    Step.of_nodeOf hsX hn hact₂
  have hBz : Disjoint (tkn zX) B :=
    Finset.disjoint_left.2 fun a ha haB => (hfr a haB).2.2.2.2.2.1 ha
  have hsm : s ∈ X.pool.dom := FMap.mem_dom_of_eq_some hsX
  obtain ⟨z', hz', hstr, -⟩ := TAct.prodAt (σ := X) hact₂ hX (i := .thr s)
    (Cfg.thr_mem_slots.2 hsm) (fun _ => by simp) (fun _ => by simp) (Cfg.part_thr_of hsX)
    (fun a ha => by
      rw [hmB] at ha
      have h1 := (hfr a ha).2.2.2.2.2.1
      exact ⟨fun h => h1 (by simp [tkn, h]), fun h => h1 (by simp [tkn, h])⟩)
    (fun ℓ r h => hacq ℓ r h)
  have hsm' : Slot.thr s ∈ (X.withTbl T₂).slots := Cfg.thr_mem_slots.2 hsm
  refine ⟨_, z', hst₂, ?_, ?_, ⟨?_, hM.tok, hM.out, hM.rest, fun m => ?_, fun m => ?_⟩⟩
  · rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hsm']
    exact hz'
  · exact (stripTok_mono hstr (Finset.singleton_subset_iff.2 hent.1)).trans
      (stripTok_union_fresh hBz)
  · exact orElse_insert_fst hM.pool s (c', p')
  · show T₂.lk.val m = if m ∈ Pc then σ.lk.val m else T'.lk.val m
    rw [hT₂l m]
    by_cases hm : m = (Lbl.ent l)
    · subst hm
      rw [ite_eq_left rfl, ite_eq_right hent.2]
    · rw [ite_eq_right hm, hM.lk m, (hact.val_ne hm).1]
  · show T₂.th.val m = if m ∈ Pc then σ.th.val m else T'.th.val m
    rw [hT₂t m]
    by_cases hm : m = (Lbl.ent l)
    · subst hm
      rw [ite_eq_left rfl, ite_eq_right hent.2]
    · rw [ite_eq_right hm, hM.th m, (hact.val_ne hm).2]

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem own_lift {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {σ : Cfg 𝔸 S W Fml Z} {X : Cfg 𝔸 S W Fml Y}
    {gE zX : Part 𝔸 W Fml} {Pc Pall : Finset 𝔸} {s : 𝔸} {B N : Finset 𝔸}
    (hst : Step M sem σ₂ gE s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      σ₂.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hM : Mrg fz σ₂ σ Pc X) (hX : BigJoin (X.part gE) X.slots zX)
    (hσs : σ.pool.val s = none) (hσt : σ.tok.val s = none)
    (hPc : Disjoint Pc (σ₂.lk.dom ∪ σ₂.th.dom)) (hdom : σ₂.lk.dom ∪ σ₂.th.dom ⊆ Pall)
    (hpo : Disjoint σ₂.pool.dom σ₂.out.dom)
    {P : Finset 𝔸} {g₂ g₂' : Part 𝔸 W Fml}
    (hg₂ : BigJoin (σ₂.part gE) σ₂.slots g₂) (hg₂' : BigJoin (σ₂'.part gE) σ₂'.slots g₂')
    (hok : (stripTok (P ∪ B) g₂').2 = (stripTok P g₂).2) (hPP : P ⊆ Pall)
    (hPPc : Disjoint P Pc)
    (hfr : ∀ a ∈ B, FreshIn σ₂ σ Pc X zX a)
    (hacq : ∀ (ℓ : 𝔸) κ p, σ₂.pool.val s = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p) →
      CellFree ℓ zX) :
    ∃ (X' : Cfg 𝔸 S W Fml Y) (gX : Part 𝔸 W Fml), Step M sem X gE s B N X' ∧
      BigJoin (X'.part gE) X'.slots gX ∧ stripTok (Pall ∪ B) gX = stripTok Pall zX ∧
      Mrg fz σ₂' σ Pc X' := by
  have hBz : Disjoint (tkn zX) B :=
    Finset.disjoint_left.2 fun a ha haB => (hfr a haB).2.2.2.2.2.1 ha
  have hXs : ∀ {e}, σ₂.pool.val s = some e → X.pool.val s = some e := fun h => by
    rw [hM.pool, h]; rfl
  have hk : ((σ.pool.val s).map fun e => (Tree.bind e.1 fun z => Tree.ret (fz z), e.2)) = none := by
    rw [hσs]; rfl
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | @fork P Q κ p pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨hfx1, hfx2, hfx3, hfxl, hfxt, hatk, haPc, -, hσa, hfol, hfot⟩ :=
      hfr a (Finset.mem_singleton_self a)
    obtain ⟨T₂, hact₂, hT₂l, hT₂t⟩ := hact.lift (T₂ := X.toTbl)
      (hfxl.trans hfol.symm) (hfxt.trans hfot.symm)
    have ht₂ := hXs ht
    have hBtkn : Disjoint (tkn zX) {a} := hBz
    have haz₂ : a ∉ zX.2.2.2.dom := fun h => hatk (by simp [tkn, h])
    have hst₂ := Step.fork (M := M) (sem := sem) (g := gE) ht₂ hP hpc hsplit hfx1
      hfx2 hact₂ hX haz₂
    set cA := κ (Sum.inr PUnit.unit) with hcA
    set cT := κ (Sum.inl a) with hcT
    have htm₂ : s ∈ X.pool.dom := FMap.mem_dom_of_eq_some ht₂
    have hts : Slot.thr s ∈ X.slots := Cfg.thr_mem_slots.2 htm₂
    have has : Slot.thr a ∉ X.slots := fun h => hfx1 (Cfg.thr_mem_slots.1 h)
    obtain ⟨E₀, hE₀, hpE⟩ := hX.take hts
    rw [Cfg.part_thr_of ht₂] at hpE
    obtain ⟨E', hE', hpp⟩ := join_assoc (join_comm hsplit) hpE
    have hts₁ : Slot.thr s ∈ (X.setThr a cA pc).slots := by
      rw [Cfg.slots_setThr]
      exact Finset.mem_insert_of_mem hts
    have hz₁ : BigJoin (((X.setThr a cA pc).setThr s cT pp).part gE)
        ((X.setThr a cA pc).setThr s cT pp).slots zX := by
      rw [Cfg.part_setThr, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts₁,
        Cfg.slots_setThr]
      exact BigJoin.add2 hts has hE₀ hE' hpp
    have ht₁ : ((X.setThr a cA pc).setThr s cT pp).pool.val s = some (cT, pp) :=
      FMap.val_insert_self _ _ _
    have htm₁ : s ∈ ((X.setThr a cA pc).setThr s cT pp).pool.dom := FMap.mem_dom_of_eq_some ht₁
    obtain ⟨z₂, hz₂, hstr, hzr⟩ := TAct.prodAt (σ := (X.setThr a cA pc).setThr s cT pp)
      hact₂ hz₁ (i := .thr s) (Cfg.thr_mem_slots.2 htm₁) (fun _ => by simp) (fun _ => by simp)
      (Cfg.part_thr_of ht₁)
      (fun b hb => by
        have e : b = a := by simpa [Lbl.made] using hb
        subst e
        exact ⟨fun h => hatk (by simp [tkn, h]), fun h => hatk (by simp [tkn, h])⟩)
      (fun _ _ h => by cases h)
    have e := Cfg.setThr_setThr ((X.setThr a cA pc).withTbl T₂) s cT cT pp pp'
    have htm' : Slot.thr s ∈ (((X.setThr a cA pc).setThr s cT pp).withTbl T₂).slots :=
      Cfg.thr_mem_slots.2 htm₁
    have hz₃ : BigJoin (((((X.setThr a cA pc).setThr s cT pp).withTbl T₂).setThr s cT
        pp').part gE)
        ((((X.setThr a cA pc).setThr s cT pp).withTbl T₂).setThr s cT pp').slots z₂ := by
      rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem htm']
      exact hz₂
    have haz' : a ∉ z₂.2.2.2.dom := by rw [hzr]; exact haz₂
    have hat : Slot.tok a ∉ ((((X.setThr a cA pc).withTbl T₂).setThr s cT pp).setThr s cT
        pp').slots :=
      fun hm => hfx3 (by
        have e1 : ((((X.setThr a cA pc).withTbl T₂).setThr s cT pp).setThr s cT pp').tok =
            X.tok := rfl
        rw [← e1]
        exact Cfg.tok_mem_slots.1 hm)
    have hg₁' : BigJoin (((((X.setThr a cA pc).withTbl T₂).setThr s cT pp').setTok a Q).part
        gE) ((((X.setThr a cA pc).withTbl T₂).setThr s cT pp').setTok a Q).slots
        ((z₂.1, z₂.2.1, z₂.2.2.1, z₂.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) := by
      rw [Cfg.part_setTok, Cfg.slots_setTok, ← e]
      exact BigJoin.put hat hz₃ (join_comm (join_runTok_of_not_mem Q haz'))
    have hstrip : stripTok (Pall ∪ {a})
        ((z₂.1, z₂.2.1, z₂.2.2.1, z₂.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) =
        stripTok Pall zX :=
      ((stripTok_eq_of_join (A := Pall ∪ {a}) (join_runTok_of_not_mem Q haz') rfl
        ((tkn_runTok a Q).trans Finset.subset_union_right)).symm.trans
        (stripTok_mono hstr Finset.subset_union_right)).trans (stripTok_union_fresh hBtkn)
    refine ⟨_, _, hst₂, hg₁', hstrip, ⟨?_, ?_, hM.out, hM.rest, fun m => ?_, fun m => ?_⟩⟩
    · exact orElse_insert_fst (orElse_insert_fst hM.pool a (cA, pc)) s (cT, pp')
    · exact orElse_insert_fst hM.tok a Q
    · show T₂.lk.val m = if m ∈ Pc then σ.lk.val m else T'.lk.val m
      rw [hT₂l m]
      by_cases hm : m = (Lbl.ent (Lbl.fork a Q : SSA.Pool.Lbl 𝔸 W Fml))
      · rw [ite_eq_left hm, ite_eq_right (by rw [hm]; exact haPc)]
      · rw [ite_eq_right hm, hM.lk m, (hact.val_ne hm).1]
    · show T₂.th.val m = if m ∈ Pc then σ.th.val m else T'.th.val m
      rw [hT₂t m]
      by_cases hm : m = (Lbl.ent (Lbl.fork a Q : SSA.Pool.Lbl 𝔸 W Fml))
      · rw [ite_eq_left hm, ite_eq_right (by rw [hm]; exact haPc)]
      · rw [ite_eq_right hm, hM.th m, (hact.val_ne hm).2]
  | @stop κ p Q ht htok hth hpQ =>
    have hsP' : s ∈ P := by
      by_contra hsP
      have a1 := Cfg.tok_whole hg₂ htok
      have a2 := (Cfg.prod_stop_own hg₂ ht hth htok).func hg₂'
      have a3 := congrArg (fun u => u.2.2.val s) hok
      simp only [Finset.union_empty] at a3
      rw [stripTok_run_of hsP, stripTok_run_of hsP, ← a2, a1] at a3
      simp at a3
    have hsP : s ∈ Pall := hPP hsP'
    have hsPc : s ∉ Pc := fun h => Finset.disjoint_left.1 hPPc hsP' h
    have ht₂ := hXs ht
    have htok₂ : X.tok.val s = some Q := by rw [hM.tok, htok]; rfl
    have hth₂ : X.th.val s = some (Q, .running) := by rw [hM.th, ite_eq_right hsPc, hth]
    refine ⟨_, _, Step.stop ht₂ htok₂ hth₂ hpQ, Cfg.prod_stop_own hX ht₂ hth₂ htok₂, ?_,
      ⟨orElse_erase_fst hM.pool hk, orElse_erase_fst hM.tok hσt, hM.out, hM.rest, hM.lk,
        fun m => ?_⟩⟩
    · rw [Finset.union_empty]
      exact stripTok_erase_run hsP zX
    · show (X.th.insert s (Q, .stopped p)).val m =
        if m ∈ Pc then σ.th.val m else (σ₂.th.insert s (Q, .stopped p)).val m
      by_cases hm : m = s
      · subst hm
        rw [FMap.val_insert_self, FMap.val_insert_self, ite_eq_right hsPc]
      · rw [FMap.val_insert_of_ne _ hm, FMap.val_insert_of_ne _ hm, hM.th m]
  | @stopRest κ p r' Q ht htok hpQ hth hjr =>
    have hsP' : s ∈ P := by
      by_contra hsP
      have a1 := Cfg.tok_whole hg₂ htok
      obtain ⟨r₀, hr₀, hz₀⟩ := Cfg.prod_stopRest hg₂ ht htok
      obtain rfl := join_func hr₀ hjr
      have a2 := hz₀.func hg₂'
      have a3 := congrArg (fun u => u.2.2.val s) hok
      simp only [Finset.union_empty] at a3
      rw [stripTok_run_of hsP, stripTok_run_of hsP, ← a2, a1] at a3
      simp at a3
    have hsP : s ∈ Pall := hPP hsP'
    have hsPc : s ∉ Pc := fun h => Finset.disjoint_left.1 hPPc hsP' h
    have ht₂ := hXs ht
    have htok₂ : X.tok.val s = some Q := by rw [hM.tok, htok]; rfl
    have hth₂ : X.th.val s = none := by rw [hM.th, ite_eq_right hsPc, hth]
    obtain ⟨rX, hjX, hzX⟩ := Cfg.prod_stopRest hX ht₂ htok₂
    obtain ⟨u, hu, hurX⟩ := join_assoc' hjX hM.rest
    obtain rfl := join_func hu hjr
    refine ⟨_, _, Step.stopRest ht₂ htok₂ hpQ hth₂ hjX, hzX, ?_,
      ⟨orElse_erase_fst hM.pool hk, orElse_erase_fst hM.tok hσt, hM.out, hurX, hM.lk, hM.th⟩⟩
    rw [Finset.union_empty]
    exact stripTok_erase_run hsP zX
  | @ret x p ht =>
    have ht₂ := hXs ht
    have hts : Slot.thr s ∈ X.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₂)
    have hto : s ∉ X.out.dom := by
      rw [hM.out]; exact Finset.disjoint_left.1 hpo (FMap.mem_dom_of_eq_some ht)
    have hos : Slot.out s ∉ X.slots := fun h => hto (Cfg.out_mem_slots.1 h)
    have hm := BigJoin.move hts hos hX
    rw [Cfg.part_thr_of ht₂] at hm
    have hout' : ((X.dropThr s).putOut s x p).out = ((σ₂.dropThr s).putOut s x p).out := by
      show X.out.insert s (x, p) = σ₂.out.insert s (x, p)
      rw [hM.out]
    refine ⟨_, zX, Step.ret ht₂, ?_, by rw [Finset.union_empty],
      ⟨orElse_erase_fst hM.pool hk, hM.tok, hout', hM.rest, hM.lk, hM.th⟩⟩
    rw [Cfg.part_putOut, Cfg.slots_putOut, Cfg.part_dropThr, Cfg.slots_dropThr]
    exact hm
  | join ht hact =>
    exact own_lift_tact ht NodeOf.join hact hM hX hPc hdom hfr
      (fun _ _ h => by cases h)
  | detach ht hact =>
    exact own_lift_tact ht NodeOf.detach hact hM hX hPc hdom hfr
      (fun _ _ h => by cases h)
  | newlock ht hact =>
    exact own_lift_tact ht NodeOf.newlock hact hM hX hPc hdom hfr
      (fun _ _ h => by cases h)
  | acquire ht hact =>
    exact own_lift_tact ht NodeOf.acquire hact hM hX hPc hdom hfr
      (fun ℓ' r' h => by cases h; exact hacq _ _ _ ht)
  | release ht hact =>
    exact own_lift_tact ht NodeOf.release hact hM hX hPc hdom hfr
      (fun _ _ h => by cases h)
  | destroy ht hact =>
    exact own_lift_tact ht NodeOf.destroy hact hM hX hPc hdom hfr
      (fun _ _ h => by cases h)

private theorem env_fresh (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {B : Finset 𝔸}
    (hLib : BackLib fz U gh.Pc D σ y.env (E.part y.env.env) x')
    (hI : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDy : Supports (↑D : Set 𝔸) y)
    (hnb₀ : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) y.env.pool ∧
      Supports (↑s₀ : Set 𝔸) y.env.env ∧ Disjoint (B ∩ y.env.free) s₀)
    (hd : Disjoint (B \ y.env.free) (D ∪ supp z.1)) {a : 𝔸} (ha : a ∈ B) :
    FreshIn y.env.pool σ gh.Pc x'.pool x'.prod a := by
  obtain ⟨-, -, hDenv, -, -, -, -, -⟩ := LzSt.supports_iff.1 hDy
  obtain ⟨hDopool, -, hDoenv, -, -⟩ := LibSt.supports_iff.1 hDenv
  have key : ∃ sa : Finset 𝔸, Supports (↑sa : Set 𝔸) σ ∧ Supports (↑sa : Set 𝔸) y.env.pool ∧
      Supports (↑sa : Set 𝔸) y.env.env ∧ gh.Pc ⊆ sa ∧ G ⊆ sa ∧ a ∉ sa := by
    by_cases haV : a ∈ y.env.free
    · obtain ⟨s₀, h₀p, h₀q, h₀d⟩ := hnb₀
      obtain ⟨s₁, h₁σ, h₁d⟩ := hI.conf
      refine ⟨s₀ ∪ s₁ ∪ gh.Pc ∪ G,
        Supports.mono h₁σ (by simp only [Finset.coe_union]; intro m hm; simp [hm]),
        Supports.mono h₀p (by simp only [Finset.coe_union]; intro m hm; simp [hm]),
        Supports.mono h₀q (by simp only [Finset.coe_union]; intro m hm; simp [hm]),
        fun m hm => by simp [hm], Finset.subset_union_right, ?_⟩
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨⟨fun h => Finset.disjoint_left.1 h₀d (Finset.mem_inter.2 ⟨ha, haV⟩) h,
        fun h => Finset.disjoint_left.1 h₁d h (Finset.mem_union_right _ haV)⟩,
        fun h => Finset.disjoint_left.1 hI.pcFree h (Finset.mem_union_right _ haV)⟩,
        fun h => Finset.disjoint_left.1 hI.gFree h haV⟩
    · exact ⟨D, hDσ, hDopool, hDoenv, hI.pcD, hI.seenG.trans hI.seenD,
        fun h => Finset.disjoint_left.1 hd (Finset.mem_sdiff.2 ⟨ha, haV⟩)
          (Finset.mem_union_left _ h)⟩
  obtain ⟨sa, hsσ, hso, hsq, hsPc, hsG, hasa⟩ := key
  have hsX : Supports (↑sa : Set 𝔸) x'.pool := Mrg.supports_pool H.fzEq hLib.mrg hso hsσ hsPc
  have hgE : E.part x'.env = E.part y.env.env := congrArg E.part hLib.env
  have hsgE : Supports (↑sa : Set 𝔸) (E.part x'.env) := by
    rw [hgE]
    exact supports_iff_supp.2 (H.named.supp_part hsG hsq)
  have hprod : BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod := by
    rw [hgE]; exact hLib.prod
  have htkn := tkn_subset_of_supports (Cfg.supports_prod hsX hsgE hprod)
  have h1 := Cfg.fresh_of_supports hsX hasa
  have h2 := Cfg.fresh_of_supports hsσ hasa
  have h3 := Cfg.fresh_of_supports hso hasa
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, fun h => hasa (htkn h),
    fun h => hasa (hsPc h), FMap.val_eq_none h2.1, FMap.val_eq_none h2.2.2.1, h3.2.2.2.1,
    h3.2.2.2.2⟩

private theorem env_own_core (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {s : 𝔸} {B N : Finset 𝔸}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₂' : Part 𝔸 W Fml}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {X' : Cfg 𝔸 S W Fml Y} {gX : Part 𝔸 W Fml}
    (hT : LzBackT M sem E fz bs gh D σ g y D' σ' x')
    (hDy : Supports (↑D : Set 𝔸) y) (hzD : supp z.1 ⊆ D)
    (hfit : FitsAt sem σ g z) (hout : σ.out = FMap.empty)
    (hI : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hd : Disjoint (B \ y.env.free) (D ∪ supp z.1))
    (hx₁ : x₁.env = ⟨σ₂', g₂', y.env.env, y.env.free \ B, y.env.priv ∪ B⟩)
    (hpl : x₁.pool = y.pool) (hpv : x₁.priv = y.priv) (hpk : x₁.park = y.park)
    (hbd : x₁.bound = y.bound) (hBs : B \ y.env.free ⊆ x₁.seen) (hNs : N ⊆ x₁.seen)
    (hPr : PrAt bs x₁)
    (hI₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ x₁
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) (E.part x₁.env.env))
    (hst₂ : Step M sem x'.pool (E.part x'.env) s B N X')
    (hna₂ : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x'.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hgX : BigJoin (X'.part (E.part x'.env)) X'.slots gX)
    (hstrip : stripTok (x'.priv ∪ B) gX = stripTok x'.priv x'.prod)
    (hM : Mrg fz σ₂' σ gh.Pc X')
    (hnb₀ : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) y.env.pool ∧
      Supports (↑s₀ : Set 𝔸) y.env.env ∧ Disjoint (B ∩ y.env.free) s₀) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs gh (D ∪ N ∪ supp z.1) σ x₁.shown x₁ D'' σ'' x'' ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') := by
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, -, hD', zT, hFT⟩ := hT
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hPr
  have hbs₂ := hbs₁
  rw [hbd] at hbs₂
  obtain rfl : pre = pre₁ := (List.append_cancel_right (hbs₂.symm.trans hbs)).symm
  obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hDy
  obtain ⟨-, -, -, hDofree, -⟩ := LibSt.supports_iff.1 hDenv
  set U := (pre.map Prod.snd).toFinset with hU
  have hsU : ∀ m ∈ x₁.seen, m ∉ U := by
    intro m hm h
    simp only [hU, List.mem_toFinset, List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact hP₁.seen c hc hm
  have hz'U : supp zT.1 ⊆ D ∪ U := by
    obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
    have hhe := back_heap_eq hP hPool hTbl hLib hI hout hcc hFT.prod
    rw [H.w1 _ _ _ hhe]
    refine Finset.union_subset ?_ ?_
    · have h1 := H.w1 _ _ _ hgcc.1
      exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
        Finset.subset_union_left
    · intro m hm
      have hc := supp_fst_subset_part hI.seenProd (mem_supp_smul.1 hm)
      have hcD : (bdPerm pre)⁻¹ m ∈ D := hI.seenD hc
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
  have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ U := by
    intro m hm
    rw [hbs] at hm
    simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact Finset.mem_union_right _ hm
    · simp only [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨c, hc, rfl⟩ := hm
      exact Finset.mem_union_left _ (hDbound c hc).2
  have hdisj : Disjoint (B \ x'.free) (D' ∪ supp zT.1) := by
    refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨hmB, hmV⟩ := Finset.mem_sdiff.1 hm
    have hmBV : m ∈ B \ y.env.free := Finset.mem_sdiff.2 ⟨hmB, fun h => hmV (hLib.free.1 h)⟩
    have hmD : m ∉ D := fun h => Finset.disjoint_left.1 hd hmBV (Finset.mem_union_left _ h)
    have hmU : m ∈ D ∪ U := by
      rcases Finset.mem_union.1 hm' with h | h
      · rcases Finset.mem_union.1 (hD' h) with h | h
        · exact Finset.mem_union_left _ h
        · exact hbsU h
      · exact hz'U h
    exact hsU m (hBs hmBV) ((Finset.mem_union.1 hmU).resolve_left hmD)
  -- the names made in the target that are stand-ins are new to it
  have hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x'.pool ∧ Supports (↑s₀ : Set 𝔸) x'.env ∧
      Disjoint (B ∩ x'.free) s₀ := by
    obtain ⟨s₀, h₀p, h₀q, h₀d⟩ := hnb₀
    obtain ⟨s₁, h₁σ, h₁d⟩ := hI.conf
    refine ⟨s₀ ∪ s₁ ∪ gh.Pc, Mrg.supports_pool H.fzEq hLib.mrg
      (Supports.mono h₀p (by simp only [Finset.coe_union]; intro m hm; simp [hm]))
      (Supports.mono h₁σ (by simp only [Finset.coe_union]; intro m hm; simp [hm]))
      Finset.subset_union_right, ?_, ?_⟩
    · rw [hLib.env]
      exact Supports.mono h₀q (by simp only [Finset.coe_union]; intro m hm; simp [hm])
    · refine Finset.disjoint_left.2 fun m hm hm' => ?_
      obtain ⟨hmB, hmF⟩ := Finset.mem_inter.1 hm
      have hmV : m ∈ y.env.free := by
        by_contra hmV
        rcases Finset.mem_union.1 (hLib.free.2.1 hmF) with h | h
        · exact hmV h
        · exact hsU m (hBs (Finset.mem_sdiff.2 ⟨hmB, hmV⟩)) (Finset.mem_sdiff.1 h).1
      rcases Finset.mem_union.1 hm' with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact Finset.disjoint_left.1 h₀d (Finset.mem_inter.2 ⟨hmB, hmV⟩) h
        · exact Finset.disjoint_left.1 h₁d h (Finset.mem_union_right _ hmV)
      · exact Finset.disjoint_left.1 hI.pcFree h (Finset.mem_union_right _ hmV)
  -- the move of the target
  have hlb : LbThr M sem E x' (B \ x'.free) N .quiet
      ⟨X', gX, x'.env, x'.free \ B, x'.priv ∪ B⟩ :=
    LbThr.own (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv) hst₂ hna₂
      hnb hgX
  have hpart : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part
      (⟨X', gX, x'.env, x'.free \ B, x'.priv ∪ B⟩ : LibSt 𝔸 S W Fml Y E.Q) =
      (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x' := hstrip
  have hF'' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part
      (⟨X', gX, x'.env, x'.free \ B, x'.priv ∪ B⟩ : LibSt 𝔸 S W Fml Y E.Q)) zT := by
    rw [hpart]
    exact hFT
  have hmv : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') false
      (D' ∪ N ∪ supp zT.1, σ', ⟨X', gX, x'.env, x'.free \ B, x'.priv ∪ B⟩) :=
    EMove.mk hFT (Or.inl ⟨hlb, fun h => absurd h (by simp)⟩) (Move.quiet (by rw [hpart]))
      ⟨_, hF''⟩ hdisj
  have hUbs : U ⊆ (bs.map Prod.snd).toFinset := by
    rw [hbs₁, List.map_append, List.toFinset_append]
    exact Finset.subset_union_left
  have hDD₁ : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, _, _, ⟨pre, hbs₁, hP₁, ?_, ?_, ?_, ?_, ?_, _, hF''⟩, Sys.Reach.move hmv⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hPool
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpl]; exact h1
    · rw [hpl]; exact h2
    · rw [hpl]; exact h3
    · rw [hpl, hpk, hpv]; exact h4
  · refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · rw [hpl, hpv, hpk]; exact hTbl.lk ℓ
    · rw [hpl, hpv, hpk]; exact hTbl.th a
  · rw [hx₁]
    refine ⟨hM.pool, hM.tok, hM.out, hM.rest, hM.lk, hM.th, ?_, hLib.env, ⟨?_, ?_, ?_⟩, ?_⟩
    · have e : E.part x'.env = E.part y.env.env := congrArg E.part hLib.env
      rw [← e]
      exact hgX
    · intro m hm
      obtain ⟨hmV, hmB⟩ := Finset.mem_sdiff.1 hm
      exact Finset.mem_sdiff.2 ⟨hLib.free.1 hmV, hmB⟩
    · intro m hm
      obtain ⟨hmV, hmB⟩ := Finset.mem_sdiff.1 hm
      rcases Finset.mem_union.1 (hLib.free.2.1 hmV) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, hmB⟩)
      · obtain ⟨hmU, hmD⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hmU, fun h₁ => ?_⟩)
        simp only [Finset.mem_union] at h₁
        rcases h₁ with (h₁ | h₁) | h₁
        · exact hmD h₁
        · exact hsU m (hNs h₁) hmU
        · exact hmD (hzD h₁)
    · intro m hm
      obtain ⟨hmU, hmD₁⟩ := Finset.mem_sdiff.1 hm
      have hmD : m ∉ D := fun h => hmD₁ (hDD₁ h)
      refine Finset.mem_sdiff.2 ⟨hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hmU, hmD⟩), fun hmB => ?_⟩
      by_cases hmV : m ∈ y.env.free
      · exact hmD (hDofree hmV)
      · exact hsU m (hBs (Finset.mem_sdiff.2 ⟨hmB, hmV⟩)) hmU
    · show x'.priv ∪ B = y.env.priv ∪ B ∪ gh.Pc
      rw [hLib.priv, Finset.union_right_comm]
  · exact fun h zz hj => LzBack.heap_inl H.valSwap H.ownSupp hI₁ hP₁ h zz hj
  · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro m hm
      rcases Finset.mem_union.1 (hD' hm) with h | h
      · exact Finset.mem_union_left _ (hDD₁ h)
      · exact Finset.mem_union_right _ h
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left
    · exact hz'U.trans (Finset.union_subset_union hDD₁ hUbs)

private theorem env_out_core (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {s : 𝔸} {B N : Finset 𝔸}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₂' : Part 𝔸 W Fml}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {X' : Cfg 𝔸 S W Fml Y} {gX : Part 𝔸 W Fml} {l₀ : MvLbl 𝔸 W Fml Y} {σ'' : Cfg 𝔸 S W Fml Y}
    {zT'' : Part 𝔸 W Fml}
    (hT : LzBackT M sem E fz bs gh D σ g y D' σ' x')
    (hDy : Supports (↑D : Set 𝔸) y) (hzD : supp z.1 ⊆ D)
    (hfit : FitsAt sem σ g z) (hout : σ.out = FMap.empty)
    (hI : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hd : Disjoint (B \ y.env.free) (D ∪ supp z.1))
    (hx₁ : x₁.env = ⟨σ₂', g₂', y.env.env, y.env.free \ B, y.env.priv⟩)
    (hpl : x₁.pool = y.pool) (hpv : x₁.priv = y.priv) (hpk : x₁.park = y.park)
    (hbd : x₁.bound = y.bound) (hBs : B \ y.env.free ⊆ x₁.seen) (hNs : N ⊆ x₁.seen)
    (hPr : PrAt bs x₁)
    (hI₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) (E.part x₁.env.env))
    (hbsT : BStep M sem x'.pool s B N l₀ X') (hmade : l₀.made = ∅)
    (hgX : BigJoin (X'.part (E.part x'.env)) X'.slots gX)
    (hMv : Move sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') l₀ σ'' (stripTok x'.priv gX))
    (hF'' : FitsAt sem σ'' (stripTok x'.priv gX) zT'')
    (hPT : ∀ pre : List (𝔸 × 𝔸), bs = pre ++ y.bound →
      BackPool (bdPerm pre) σ y σ' → BackTbl (bdPerm pre) gh.Pc σ y σ' →
      BackPool (bdPerm pre) σ₁ y σ'' ∧ BackTbl (bdPerm pre) gh.Pc σ₁ y σ'')
    (hM : Mrg fz σ₂' σ₁ gh.Pc X')
    (hnb₀ : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) y.env.pool ∧
      Supports (↑s₀ : Set 𝔸) y.env.env ∧ Disjoint (B ∩ y.env.free) s₀) :
    ∃ (D'' : Finset 𝔸) (σ''' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs gh (D ∪ N ∪ supp z.1) σ₁ x₁.shown x₁ D'' σ''' x'' ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ''', x'') := by
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, -, hD', zT, hFT⟩ := hT
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hPr
  have hbs₂ := hbs₁
  rw [hbd] at hbs₂
  obtain rfl : pre = pre₁ := (List.append_cancel_right (hbs₂.symm.trans hbs)).symm
  obtain ⟨-, -, hDenv, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hDy
  obtain ⟨-, -, -, hDofree, -⟩ := LibSt.supports_iff.1 hDenv
  set U := (pre.map Prod.snd).toFinset with hU
  have hsU : ∀ m ∈ x₁.seen, m ∉ U := by
    intro m hm h
    simp only [hU, List.mem_toFinset, List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact hP₁.seen c hc hm
  have hz'U : supp zT.1 ⊆ D ∪ U := by
    obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
    have hhe := back_heap_eq hP hPool hTbl hLib hI hout hcc hFT.prod
    rw [H.w1 _ _ _ hhe]
    refine Finset.union_subset ?_ ?_
    · have h1 := H.w1 _ _ _ hgcc.1
      exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
        Finset.subset_union_left
    · intro m hm
      have hc := supp_fst_subset_part hI.seenProd (mem_supp_smul.1 hm)
      have hcD : (bdPerm pre)⁻¹ m ∈ D := hI.seenD hc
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
  have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ U := by
    intro m hm
    rw [hbs] at hm
    simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact Finset.mem_union_right _ hm
    · simp only [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨c, hc, rfl⟩ := hm
      exact Finset.mem_union_left _ (hDbound c hc).2
  have hdisj : Disjoint (B \ x'.free) (D' ∪ supp zT.1) := by
    refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨hmB, hmV⟩ := Finset.mem_sdiff.1 hm
    have hmBV : m ∈ B \ y.env.free := Finset.mem_sdiff.2 ⟨hmB, fun h => hmV (hLib.free.1 h)⟩
    have hmD : m ∉ D := fun h => Finset.disjoint_left.1 hd hmBV (Finset.mem_union_left _ h)
    have hmU : m ∈ D ∪ U := by
      rcases Finset.mem_union.1 hm' with h | h
      · rcases Finset.mem_union.1 (hD' h) with h | h
        · exact Finset.mem_union_left _ h
        · exact hbsU h
      · exact hz'U h
    exact hsU m (hBs hmBV) ((Finset.mem_union.1 hmU).resolve_left hmD)
  -- the names made in the target that are stand-ins are new to it
  have hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x'.pool ∧ Supports (↑s₀ : Set 𝔸) x'.env ∧
      Disjoint (B ∩ x'.free) s₀ := by
    obtain ⟨s₀, h₀p, h₀q, h₀d⟩ := hnb₀
    obtain ⟨s₁, h₁σ, h₁d⟩ := hI.conf
    refine ⟨s₀ ∪ s₁ ∪ gh.Pc, Mrg.supports_pool H.fzEq hLib.mrg
      (Supports.mono h₀p (by simp only [Finset.coe_union]; intro m hm; simp [hm]))
      (Supports.mono h₁σ (by simp only [Finset.coe_union]; intro m hm; simp [hm]))
      Finset.subset_union_right, ?_, ?_⟩
    · rw [hLib.env]
      exact Supports.mono h₀q (by simp only [Finset.coe_union]; intro m hm; simp [hm])
    · refine Finset.disjoint_left.2 fun m hm hm' => ?_
      obtain ⟨hmB, hmF⟩ := Finset.mem_inter.1 hm
      have hmV : m ∈ y.env.free := by
        by_contra hmV
        rcases Finset.mem_union.1 (hLib.free.2.1 hmF) with h | h
        · exact hmV h
        · exact hsU m (hBs (Finset.mem_sdiff.2 ⟨hmB, hmV⟩)) (Finset.mem_sdiff.1 h).1
      rcases Finset.mem_union.1 hm' with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact Finset.disjoint_left.1 h₀d (Finset.mem_inter.2 ⟨hmB, hmV⟩) h
        · exact Finset.disjoint_left.1 h₁d h (Finset.mem_union_right _ hmV)
      · exact Finset.disjoint_left.1 hI.pcFree h (Finset.mem_union_right _ hmV)
  -- the move of the target
  have hlb : LbThr M sem E x' (B \ x'.free) N l₀ ⟨X', gX, x'.env, x'.free \ B, x'.priv⟩ :=
    LbThr.out (E := E) (q := x'.env) (g₁ := x'.prod) (V := x'.free) (P := x'.priv) hbsT hmade
      hnb hgX
  have hmv : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') false
      (D' ∪ N ∪ supp zT.1, σ'', ⟨X', gX, x'.env, x'.free \ B, x'.priv⟩) :=
    EMove.mk hFT (Or.inl ⟨hlb, fun h => absurd h (by simp)⟩) hMv ⟨_, hF''⟩ hdisj
  have hUbs : U ⊆ (bs.map Prod.snd).toFinset := by
    rw [hbs₁, List.map_append, List.toFinset_append]
    exact Finset.subset_union_left
  have hDD₁ : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨hPool, hTbl⟩ := hPT pre hbs hPool hTbl
  refine ⟨_, _, _, ⟨pre, hbs₁, hP₁, ?_, ?_, ?_, ?_, ?_, _, hF''⟩, Sys.Reach.move hmv⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hPool
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpl]; exact h1
    · rw [hpl]; exact h2
    · rw [hpl]; exact h3
    · rw [hpl, hpk, hpv]; exact h4
  · refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · rw [hpl, hpv, hpk]; exact hTbl.lk ℓ
    · rw [hpl, hpv, hpk]; exact hTbl.th a
  · rw [hx₁]
    refine ⟨hM.pool, hM.tok, hM.out, hM.rest, hM.lk, hM.th, ?_, hLib.env, ⟨?_, ?_, ?_⟩, ?_⟩
    · have e : E.part x'.env = E.part y.env.env := congrArg E.part hLib.env
      rw [← e]
      exact hgX
    · intro m hm
      obtain ⟨hmV, hmB⟩ := Finset.mem_sdiff.1 hm
      exact Finset.mem_sdiff.2 ⟨hLib.free.1 hmV, hmB⟩
    · intro m hm
      obtain ⟨hmV, hmB⟩ := Finset.mem_sdiff.1 hm
      rcases Finset.mem_union.1 (hLib.free.2.1 hmV) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, hmB⟩)
      · obtain ⟨hmU, hmD⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hmU, fun h₁ => ?_⟩)
        simp only [Finset.mem_union] at h₁
        rcases h₁ with (h₁ | h₁) | h₁
        · exact hmD h₁
        · exact hsU m (hNs h₁) hmU
        · exact hmD (hzD h₁)
    · intro m hm
      obtain ⟨hmU, hmD₁⟩ := Finset.mem_sdiff.1 hm
      have hmD : m ∉ D := fun h => hmD₁ (hDD₁ h)
      refine Finset.mem_sdiff.2 ⟨hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hmU, hmD⟩), fun hmB => ?_⟩
      by_cases hmV : m ∈ y.env.free
      · exact hmD (hDofree hmV)
      · exact hsU m (hBs (Finset.mem_sdiff.2 ⟨hmB, hmV⟩)) hmU
    · exact hLib.priv
  · exact fun h zz hj => LzBack.heap_inl H.valSwap H.ownSupp hI₁ hP₁ h zz hj
  · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro m hm
      rcases Finset.mem_union.1 (hD' hm) with h | h
      · exact Finset.mem_union_left _ (hDD₁ h)
      · exact Finset.mem_union_right _ h
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left
    · exact hz'U.trans (Finset.union_subset_union hDD₁ hUbs)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem slots_lkIns {V : Type u} {τ : Cfg 𝔸 S W Fml V} {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} {j : Slot 𝔸} (hj : j ∈ τ.slots) :
    j ∈ (τ.withTbl (τ.toTbl.lkIns ℓ e)).slots := by
  cases j with
  | lock n =>
    rw [Cfg.lock_mem_slots] at hj ⊢
    show n ∈ (τ.lk.insert ℓ e).dom
    rw [FMap.dom_insert]
    exact Finset.mem_insert_of_mem hj
  | _ => simp_all [Cfg.withTbl, Tbl.lkIns]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem part_lkIns_setThr {V : Type u} {τ : Cfg 𝔸 S W Fml V} {ℓ s : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R V} {p g : Part 𝔸 W Fml}
    {j : Slot 𝔸} (hjs : j ≠ .thr s) (hjl : j ≠ .lock ℓ) :
    ((τ.withTbl (τ.toTbl.lkIns ℓ e)).setThr s c p).part g j = τ.part g j := by
  rw [Cfg.part_setThr, Function.update_of_ne hjs]
  cases j with
  | lock n =>
    have hn : n ≠ ℓ := fun h => hjl (by rw [h])
    show (((τ.lk.insert ℓ e).val n).map fun e => e.2.part).getD emp = _
    rw [FMap.val_insert_of_ne _ hn]
    rfl
  | _ => rfl

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem own_acq_free {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {σ : Cfg 𝔸 S W Fml Z}
    {X : Cfg 𝔸 S W Fml Y} {gE zX g z g₂' : Part 𝔸 W Fml} {Pc Pp : Finset 𝔸} {s ℓ : 𝔸}
    {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hM : Mrg fz σ₂ σ Pc X) (hX : BigJoin (X.part gE) X.slots zX)
    (hst : Step M sem σ₂ gE s B N σ₂') (hg₂' : BigJoin (σ₂'.part gE) σ₂'.slots g₂')
    (hs : σ₂.pool.val s = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p)) (hfit : FitsAt sem σ g z)
    (hdom : σ₂.lk.dom ∪ σ₂.th.dom ⊆ Pp) (hPσ : Disjoint Pp (σ.lk.dom ∪ σ.th.dom))
    (hPc : Disjoint Pc (σ₂.lk.dom ∪ σ₂.th.dom)) :
    CellFree ℓ zX := by
  -- the step is the `acquire`
  have hact0 : ∃ (r p' : Part 𝔸 W Fml) (cl : LCell Fml) (p₀ p₁ : Part 𝔸 W Fml)
      (c' : Tree (thrSigF 𝔸 Fml S).R Y), cl.held = false ∧ Join p₀ (cell W ℓ cl) p ∧
      σ₂.lk.val ℓ = some (cl.fml, .free r) ∧ Join p₀ (cell W ℓ (cl.setHeld true)) p₁ ∧
      Join p₁ r p' ∧ σ₂' = (σ₂.withTbl (σ₂.toTbl.lkIns ℓ (cl.fml, .held))).setThr s c' p' := by
    have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act}
        {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y} {p' : Part 𝔸 W Fml},
        σ₂.pool.val s = some (Tree.node a' κ', p') → a' = ⟨.inr .acquire, ℓ⟩ ∧ p' = p := by
      intro a' κ' p' h
      rw [hs] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨(Tree.node_act_inj h1).symm, h2.symm⟩
    cases hst with
    | base ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (by simp)
    | fork ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (fun h => by cases h)
    | stop ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (fun h => by cases h)
    | stopRest ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (fun h => by cases h)
    | ret ht =>
      rw [hs] at ht
      exact absurd (Prod.mk.inj (Option.some.inj ht)).1.symm (Tree.ret_ne_node _ _ _)
    | join ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (fun h => by cases h)
    | detach ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (fun h => by cases h)
    | newlock ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (fun h => by cases h)
    | release ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (fun h => by cases h)
    | destroy ht => exact absurd (congrArg (fun a => a.kind) (hk ht).1) (fun h => by cases h)
    | @acquire ℓ' κ' p' r p'' T' ht hact =>
      obtain ⟨h1, rfl⟩ := hk ht
      cases h1
      cases hact with
      | acquire _ cl _ hh hj hl hj₁ hj' => exact ⟨r, p'', cl, _, _, _, hh, hj, hl, hj₁, hj', rfl⟩
  obtain ⟨r, p', cl, p₀, p₁, c', hh, hj, hl, hj₁, hj', rfl⟩ := hact0
  have hℓd : ℓ ∈ σ₂.lk.dom := FMap.mem_dom_of_eq_some hl
  have hℓPc : ℓ ∉ Pc := fun h => Finset.disjoint_left.1 hPc h (Finset.mem_union_left _ hℓd)
  have hzℓ : z.2.2.1.val ℓ = none := by
    rw [hfit.agree.cells ℓ]
    have : σ.lk.val ℓ = none := FMap.val_eq_none fun h =>
      Finset.disjoint_left.1 hPσ (hdom (Finset.mem_union_left _ hℓd)) (Finset.mem_union_left _ h)
    rw [this]; rfl
  -- a part that joins with a held cell has no held cell
  have cf : ∀ {a b c : Part 𝔸 W Fml}, Join a b c →
      (∃ cb : LCell Fml, b.2.2.1.val ℓ = some cb ∧ cb.held = true) → CellFree ℓ a := by
    intro a b c h ⟨cb, hb, hcb⟩ ca hca
    cases hc : ca.held
    · rfl
    · have := cells_at h ℓ
      rw [hca, hb] at this
      exact (held_clash this hc hcb).elim
  have hcell : ∀ c₀ : LCell Fml, (cell W ℓ c₀).2.2.1.val ℓ = some c₀ := fun c₀ => by
    simp [cell]
  have hp₁ : ∃ c₁ : LCell Fml, p₁.2.2.1.val ℓ = some c₁ ∧ c₁.held = true := by
    have := cells_at (join_comm hj₁) ℓ
    rw [hcell] at this
    exact held_of_ojoin this (by simp [LCell.setHeld])
  have hp' : ∃ c₁ : LCell Fml, p'.2.2.1.val ℓ = some c₁ ∧ c₁.held = true := by
    obtain ⟨c₁, hc₁, hh₁⟩ := hp₁
    have := cells_at hj' ℓ
    rw [hc₁] at this
    exact held_of_ojoin this hh₁
  have hpf : CellFree ℓ p := CellFree.join hj (cf hj₁ ⟨_, hcell _, by simp [LCell.setHeld]⟩)
    (fun c₀ hc₀ => by rw [hcell] at hc₀; cases hc₀; exact hh)
  have hrf : CellFree ℓ r := cf (join_comm hj') hp₁
  obtain ⟨E₀, hE₀, hpE⟩ := Cfg.take_thr hg₂' (FMap.val_insert_self _ _ _)
  have hEf : CellFree ℓ E₀ := cf (join_comm hpE) hp'
  -- the parts of the pool of the source and of the old threads
  have emp_of : ∀ {V : Type u} {τ : Cfg 𝔸 S W Fml V} {g₀ : Part 𝔸 W Fml} {j : Slot 𝔸},
      j ∉ τ.slots → τ.part g₀ j = emp := by
    intro V τ g₀ j hj
    cases j with
    | thr t => simp only [Cfg.thr_mem_slots] at hj; simp [Cfg.part, FMap.val_eq_none hj]
    | tok t => simp only [Cfg.tok_mem_slots] at hj; simp [Cfg.part, Cfg.tokPart, FMap.val_eq_none hj]
    | lock t => simp only [Cfg.lock_mem_slots] at hj; simp [Cfg.part, FMap.val_eq_none hj]
    | ent t => simp only [Cfg.ent_mem_slots] at hj; simp [Cfg.part, FMap.val_eq_none hj]
    | out t => simp only [Cfg.out_mem_slots] at hj; simp [Cfg.part, FMap.val_eq_none hj]
    | rest => exact absurd Cfg.rest_mem_slots hj
    | env => exact absurd Cfg.env_mem_slots hj
  have hσf : ∀ j, CellFree ℓ (σ.part g j) := by
    intro j
    by_cases hj : j ∈ σ.slots
    · exact CellFree.of_sub_none (sub_of_slot hfit.prod hj) hzℓ
    · rw [emp_of hj]; exact CellFree.emp ℓ
  have hσ₂f : ∀ j, j ≠ .thr s → CellFree ℓ (σ₂.part gE j) := by
    intro j hjs
    by_cases hjl : j = .lock ℓ
    · subst hjl
      simp only [Cfg.part, hl]
      exact hrf
    by_cases hj : j ∈ σ₂.slots
    · have e := part_lkIns_setThr (τ := σ₂) (g := gE) (e := (cl.fml, .held)) (c := c') (p := p') hjs hjl
      have hj' : j ∈ ((σ₂.withTbl (σ₂.toTbl.lkIns ℓ (cl.fml, .held))).setThr s c' p').slots.erase
          (.thr s) := by
        refine Finset.mem_erase.2 ⟨hjs, ?_⟩
        rw [Cfg.slots_setThr]
        exact Finset.mem_insert_of_mem (slots_lkIns hj)
      have := sub_of_slot hE₀ hj'
      rw [e] at this
      exact CellFree.of_sub this hEf
    · rw [emp_of hj]; exact CellFree.emp ℓ
  refine CellFree.bigJoin hX fun j _ => ?_
  cases j with
  | thr t =>
    show CellFree ℓ (((X.pool.val t).map Prod.snd).getD emp)
    rw [hM.pool t]
    cases h₂ : σ₂.pool.val t with
    | some e =>
      have := hσ₂f (.thr t)
      by_cases hts : t = s
      · subst hts
        rw [hs] at h₂
        cases h₂
        exact hpf
      · have h3 := this (fun h => hts (by cases h; rfl))
        simp only [Cfg.part, h₂] at h3
        exact h3
    | none =>
      have h3 := hσf (.thr t)
      simp only [Cfg.part] at h3
      cases h₃ : σ.pool.val t with
      | none => exact CellFree.emp ℓ
      | some e => rw [h₃] at h3; exact h3
  | tok t =>
    intro c₀ hc₀
    simp only [Cfg.part, Cfg.tokPart] at hc₀
    cases h : X.tok.val t with
    | none =>
      rw [h] at hc₀
      exact CellFree.emp ℓ c₀ hc₀
    | some Q =>
      rw [h] at hc₀
      simp [runTok] at hc₀
  | lock n =>
    show CellFree ℓ (((X.lk.val n).map fun e => e.2.part).getD emp)
    rw [hM.lk n]
    split_ifs
    · exact hσf (.lock n)
    · exact hσ₂f (.lock n) (by simp)
  | ent n =>
    show CellFree ℓ (((X.th.val n).map fun e => e.2.part).getD emp)
    rw [hM.th n]
    split_ifs
    · exact hσf (.ent n)
    · exact hσ₂f (.ent n) (by simp)
  | out t =>
    show CellFree ℓ (((X.out.val t).map Prod.snd).getD emp)
    rw [hM.out]
    exact hσ₂f (.out t) (by simp)
  | rest => exact CellFree.join hM.rest (hσ₂f .rest (by simp)) (hσf .rest)
  | env => exact hσ₂f .env (by simp)

theorem proof_back_env_thr_own (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {g₂ g₂' : Part 𝔸 W Fml} {q : E.Q}
    {s : 𝔸} {B V P : Finset 𝔸}
    (hl : LRel NoRes l l₀) (hy : y.env = ⟨σ₂, g₂, q, V, P⟩)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (_hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (B \ V) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (B ∩ V) s₀)
    (hg₂' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₂')
    (hst : Step M sem σ₂ (E.part q) s B N σ₂') (hl₀ : l₀ = .quiet)
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      σ₂.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hx : x₁.env = ⟨σ₂', g₂', q, V \ B, P ∪ B⟩)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown)
    (hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
      Disjoint y.env.pool.pool.dom y.env.pool.out.dom) :
    BackRestAt M sem E fz own G bs gh D σ g z y (B \ V) N l false σ₁ g₁ x₁ := by
  intro D' σ' x' hT hI hDσ hDy hfit hlw hlw' hmv hF₁ hd hout hout₁ hPr hgs hgs₁ hNs hHeap₁ hI₁
  subst hl₀
  cases hl
  cases hmv with
  | quiet hgg =>
  obtain ⟨hpl, -, hpv, hbd, hsn, hpk⟩ := hkeep
  obtain ⟨pre, -, -, -, -, hLib, -⟩ := id hT
  have hσ₂ : σ₂ = y.env.pool := by rw [hy]
  have hg₂e : g₂ = y.env.prod := by rw [hy]
  have hVe : V = y.env.free := by rw [hy]
  have hPe : P = y.env.priv := by rw [hy]
  have hqe : q = x'.env := by rw [hLib.env, hy]
  subst hσ₂ hg₂e hVe hPe hqe
  have hqy : x'.env = y.env.env := hLib.env
  rw [hqy] at hx hnb
  have hBs : B \ y.env.free ⊆ x₁.seen := by
    rw [hsn]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hsm : s ∈ y.env.pool.pool.dom := by
    cases hst <;> exact FMap.mem_dom_of_eq_some (by assumption)
  have hX : BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod := by
    rw [hqy]; exact hLib.prod
  have hg₂ : BigJoin (y.env.pool.part (E.part x'.env)) y.env.pool.slots y.env.prod := by
    rw [hqy]; exact hI.libProd
  have hok' : (stripTok (y.env.priv ∪ B) g₂').2 = (stripTok y.env.priv y.env.prod).2 := by
    have h1 : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) MvLbl.quiet
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) := hok
    have h2 : (stripTok x₁.env.priv x₁.env.prod).2 = (stripTok y.env.priv y.env.prod).2 := h1
    rw [hx] at h2
    exact h2
  have hPc : Disjoint gh.Pc (y.env.pool.lk.dom ∪ y.env.pool.th.dom) :=
    Finset.disjoint_of_subset_right (fun m hm => by
      simp only [Finset.mem_union] at hm ⊢; tauto) hI.pcApart
  have hPPc : Disjoint y.env.priv gh.Pc :=
    (Finset.disjoint_of_subset_right (fun m hm => by
      simp only [Finset.mem_union] at hm ⊢; tauto) hI.pcApart).symm
  have hPP : y.env.priv ⊆ x'.priv := by rw [hLib.priv]; exact Finset.subset_union_left
  obtain ⟨X', gX, hst₂, hgX, hstrip, hM'⟩ := own_lift hst hna hLib.mrg hX
    (FMap.val_eq_none (Finset.disjoint_left.1 hI.libThr hsm))
    (FMap.val_eq_none fun h => Finset.disjoint_left.1 hI.libTok h (Finset.mem_union_left _ hsm))
    hPc (hold.1.trans hPP) hold.2 hg₂ hg₂' hok' hPP hPPc
    (fun a ha => env_fresh H hLib hI hDσ hDy hnb hd ha)
    (fun ℓ κ p hs => own_acq_free (ℓ := ℓ) (κ := κ) (p := p) hLib.mrg hX hst hg₂' hs hfit
      hold.1 hI.libPrivApart hPc)
  have hna₂ : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x'.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p) := by
    intro k v κ p h
    obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hsm
    rw [hLib.pool, he] at h
    exact hna k v κ p (he.trans h)
  obtain ⟨D'', σ'', x'', hrel, hreach⟩ := env_own_core H hT hDy hzD hfit hout hI hd hx hpl hpv
    hpk hbd hBs hNs hPr hI₁ hst₂ hna₂ hgX hstrip hM' hnb
  exact ⟨D'', σ'', x'', hrel, fun _ => hreach, fun h => absurd h (by simp)⟩

private theorem join_4 {L : Type*} [SepAlg L] {a b c d ab cd z : L} (h1 : Join a b ab) (h2 : Join c d cd)
    (h3 : Join ab cd z) : ∃ ac bd, Join a c ac ∧ Join b d bd ∧ Join ac bd z := by
  obtain ⟨bcd, hbcd, h4⟩ := join_assoc h1 h3
  obtain ⟨bd, hbd, h5⟩ := join_assoc' hbcd (join_comm h2)
  obtain ⟨ac, hac, h6⟩ := join_assoc' h4 (join_comm h5)
  exact ⟨ac, bd, hac, hbd, h6⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem BackLib.split {Q : Type u} {fz : Z → Y} {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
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
  obtain ⟨ac, bd, hac, hbd, hz⟩ := join_4 hL.rest hRAC hRj
  obtain rfl : ac = o.prod := join_func hac hRoj
  refine ⟨bd, hz, fun g₀ X Y hX hY => ?_⟩
  obtain ⟨Ro', hRo', hX'⟩ := hX.take Cfg.rest_mem_slots
  have hor' : o.pool.part g₀ .rest = o.pool.rest := rfl
  rw [hor'] at hX'
  obtain ⟨u, w, hu, hw, hw'⟩ := join_4 hX' hbd hY
  obtain rfl := join_func hu hL.rest
  refine BigJoin.of_take Cfg.rest_mem_slots ?_ hw'
  rw [hsplit]
  exact BigJoin.union hdisj (hRo'.congr fun i hi => ((hAx i hi).2 g₀).symm)
    (hC₀.congr fun i hi => (hBe i hi g₀).symm) hw

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem Cfg.bj_decomp {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g) σ.slots z) :
    ∃ R₁ t, BigJoin (σ.part emp) ((σ.slots.erase .env).erase .rest) R₁ ∧ Join σ.rest R₁ t ∧
      Join g t z := by
  obtain ⟨R, hR, hj⟩ := h.take Cfg.env_mem_slots
  obtain ⟨R₁, hR₁, hj₁⟩ := hR.take (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩)
  refine ⟨R₁, R, hR₁.congr fun i hi => ?_, hj₁, hj⟩
  have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  cases i <;> first | rfl | exact absurd rfl h1

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem Cfg.bj_comp {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z R₁ t : Part 𝔸 W Fml}
    (h1 : BigJoin (σ.part emp) ((σ.slots.erase .env).erase .rest) R₁) (h2 : Join σ.rest R₁ t)
    (h3 : Join g t z) : BigJoin (σ.part g) σ.slots z := by
  refine BigJoin.of_take Cfg.env_mem_slots (BigJoin.of_take
    (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩) (h1.congr fun i hi => ?_) h2) h3
  have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  cases i <;> first | rfl | exact absurd rfl h1

private theorem snd_join_eq {a a' b c c' : Part 𝔸 W Fml} (h : Join a b c) (h' : Join a' b c')
    (e : a.2 = a'.2) : c.2 = c'.2 := by
  obtain ⟨-, h1, h2, h3⟩ := part_join_iff.1 h
  obtain ⟨-, h1', h2', h3'⟩ := part_join_iff.1 h'
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := a'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  simp only at h1 h2 h3 h1' h2' h3'
  exact Prod.ext (join_func h1 h1') (Prod.ext (join_func h2 h2') (join_func h3 h3'))

private theorem env_out_fit (_H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D D₁ : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)} {C : Part 𝔸 W Fml}
    (hbs : bs = pre ++ y.bound) (hP : Proph pre y) (hP₁ : Proph pre x₁)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hfit' : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x'))
    (hC : Join y.env.prod C x'.prod)
    (_hCs : ∀ g₀ X Y, BigJoin (y.env.pool.part g₀) y.env.pool.slots X → Join X C Y →
      BigJoin (x'.pool.part g₀) x'.pool.slots Y)
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh D₁ σ x₁
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) (E.part x₁.env.env))
    (hfit : FitsAt sem σ g z) (hfits₁ : Fits sem σ g₁) (hout : σ.out = FMap.empty)
    (_hg : g = y.shown ∧ g₁ = x₁.shown) (hheap : HeapOk bs g₁ x₁)
    (hoo : x₁.env.prod.2 = y.env.prod.2)
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkb : x₁.bound = y.bound) :
    ∃ X'', Join x₁.env.prod C X'' ∧ Fits sem σ' (stripTok (y.env.priv ∪ gh.Pc) X'') := by
  set ρ := bdPerm pre with hρ
  set o := y.env.prod with ho
  set o₁ := x₁.env.prod with ho₁
  -- the heap of the target before
  obtain ⟨zT, hFT⟩ := hfit'
  obtain ⟨R₁, t, h1, h2, h3⟩ := Cfg.bj_decomp hFT.prod
  obtain ⟨cc, hcc, -⟩ := Cfg.take_env hfit.prod
  have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hFT.prod
  obtain ⟨Ry, hRy, hjy⟩ := Cfg.take_env hInv.prodOk
  have hjy1 : Join o.1 Ry.1 y.prod.1 := (part_join_iff.1 hjy).1
  have hfixP : ∀ (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (D₀ : Finset 𝔸) gL,
      BackInv sem own G gh D₀ σ x gL (E.part x.env.env) → Proph pre x →
      ρ • x.env.prod.1 = x.env.prod.1 := by
    intro x D₀ gL hI hPx
    obtain ⟨s₀, -, hs₀, hss, hsw⟩ := hI.libFix
    have hs1 : Supports (↑s₀ : Set 𝔸) x.env.prod.1 := fun π hπ =>
      congrArg Prod.fst ((LibSt.supports_iff.1 hs₀).2.1 π hπ)
    exact Proph.fix_smul hPx hs1 hss hsw
  have hfo : ρ • o.1 = o.1 := hfixP y _ _ hInv hP
  have hfo₁ : ρ • o₁.1 = o₁.1 := hfixP x₁ _ _ hInv₁ hP₁
  have hjyρ := NomSepAlg.join_smul ρ hjy1
  rw [hfo] at hjyρ
  -- `zT.1 = o.1 · (cc.1 · ρ Ry.1)` and `zT.1 = o.1 · (C.1 · t.1)`
  obtain ⟨K1, hK1, hzK1⟩ := join_assoc' hhe (join_comm hjyρ)
  have h3' : Join x'.prod.1 t.1 zT.1 := (part_join_iff.1 h3).1
  have hC1 : Join o.1 C.1 x'.prod.1 := (part_join_iff.1 hC).1
  obtain ⟨K2, hK2, hzK2⟩ := join_assoc hC1 h3'
  have hKK : K1 = K2 := join_cancel hzK1 (join_comm hzK2)
  -- the heap after
  obtain ⟨z₁, hF₁⟩ := hfits₁
  obtain ⟨cc₁, hcc₁, hg₁⟩ := Cfg.take_env hF₁.prod
  have ecc : cc₁ = cc := hcc₁.func (Cfg.env_others hcc)
  rw [ecc] at hg₁
  have hg₁1 : Join g₁.1 cc.1 z₁.1 := (part_join_iff.1 hg₁).1
  have hbs₁ : bs = pre ++ x₁.bound := by rw [hkb]; exact hbs
  obtain ⟨w, hw⟩ := hheap pre hbs₁ cc.1 z₁.1 (join_comm hg₁1)
  obtain ⟨Ry', hRy', hjy'⟩ := Cfg.take_env hprod
  have eRy : Ry' = Ry := hRy'.func (Cfg.env_others hRy)
  rw [eRy] at hjy'
  have hjx1 : Join o₁.1 Ry.1 x₁.prod.1 := (part_join_iff.1 hjy').1
  have hjxρ := NomSepAlg.join_smul ρ hjx1
  rw [hfo₁] at hjxρ
  obtain ⟨K1', hK1', hwK⟩ := join_assoc' hw (join_comm hjxρ)
  obtain rfl : K1' = K1 := join_func hK1' hK1
  rw [hKK] at hwK
  obtain ⟨X1, hX1, hX1t⟩ := join_assoc' (join_comm hwK) hK2
  -- the product after and the fit
  obtain ⟨-, hC2, hC3, hC4⟩ := part_join_iff.1 hC
  have hX : Join o₁ C (X1, x'.prod.2) := by
    refine part_join_iff.2 ⟨hX1, ?_, ?_, ?_⟩
    · rw [hoo]; exact hC2
    · rw [hoo]; exact hC3
    · rw [hoo]; exact hC4
  have hpv : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x' = stripTok (y.env.priv ∪ gh.Pc) x'.prod := by
    show stripTok x'.priv x'.prod = _
    rw [hLib.priv]
  rw [hpv] at h3
  obtain ⟨-, h32, h33, h34⟩ := part_join_iff.1 h3
  have hz : Join (stripTok (y.env.priv ∪ gh.Pc) (X1, x'.prod.2)) t (w, zT.2) :=
    part_join_iff.2 ⟨hX1t, h32, h33, h34⟩
  refine ⟨_, hX, (w, zT.2), ⟨Cfg.bj_comp h1 h2 hz, ?_, hFT.good, hFT.out⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := hFT.agree
  exact ⟨a1, a2, a3, a4⟩

omit [Nominal 𝔸 Y] in
omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem prod_setThr_swap {τ Xc : Cfg 𝔸 S W Fml Y} {t : 𝔸} {c0 c' : Tree (thrSigF 𝔸 Fml S).R Y}
    {gE p q' g g' xp C X'' : Part 𝔸 W Fml}
    (hτt : τ.pool.val t = some (c0, p)) (hXt : Xc.pool.val t = some (c0, p))
    (hτ : BigJoin (τ.part gE) τ.slots g)
    (hτ' : BigJoin ((τ.setThr t c' q').part gE) (τ.setThr t c' q').slots g')
    (hX : BigJoin (Xc.part gE) Xc.slots xp) (hC : Join g C xp) (hC' : Join g' C X'') :
    BigJoin ((Xc.setThr t c' q').part gE) (Xc.setThr t c' q').slots X'' := by
  have hmτ : Slot.thr t ∈ τ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hτt)
  have hmX : Slot.thr t ∈ Xc.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hXt)
  rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hmτ, Cfg.part_setThr] at hτ'
  rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hmX, Cfg.part_setThr]
  obtain ⟨Ro, hRo, hjo⟩ := hτ.take hmτ
  obtain ⟨Ro', hRo', hjo'⟩ := hτ'.take hmτ
  obtain ⟨R, hR, hj⟩ := hX.take hmX
  rw [Cfg.part_thr_of hτt] at hjo
  rw [Cfg.part_thr_of hXt] at hj
  rw [Function.update_self] at hjo'
  have eRo : Ro' = Ro := (hRo'.congr fun i hi =>
    Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).func hRo
  subst eRo
  obtain ⟨RC, hRC, hpRC⟩ := join_assoc hjo hC
  have eR : RC = R := join_cancel (join_comm hpRC) (join_comm hj)
  subst eR
  obtain ⟨RC', hRC', hqRC⟩ := join_assoc hjo' hC'
  obtain rfl : RC' = RC := join_func hRC' hRC
  refine BigJoin.of_take hmX (hR.congr fun i hi => ?_) ?_
  · exact (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm
  · rw [Function.update_self]; exact hqRC

private theorem back_env_out_base (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {σ₂ : Cfg 𝔸 S W Fml Y} {g₂ g₂' : Part 𝔸 W Fml} {q : E.Q}
    {s : 𝔸} {B V P : Finset 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {g₀ w : W} {b : S.Ret k} {w' h' : W}
    (hl : LRel NoRes l (.quiet : MvLbl 𝔸 W Fml Y)) (hy : y.env = ⟨σ₂, g₂, q, V, P⟩)
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (B \ V) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (B ∩ V) s₀)
    (hg₂' : BigJoin ((σ₂.setThr s (κ b) (h', p.2)).part (E.part q))
      (σ₂.setThr s (κ b) (h', p.2)).slots g₂')
    (hs : σ₂.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p)) (hnf : M.step ⟨k, v⟩ p.1 ≠ none)
    (hj : Join p.1 g₀ w) (hact : M.ActStep ⟨k, v⟩ w B b w') (hj' : Join h' g₀ w')
    (hdv : Disjoint B (supp v)) (hsN : supp b ∪ supp h' ⊆ N)
    (hx : x₁.env = ⟨σ₂.setThr s (κ b) (h', p.2), g₂', q, V \ B, P⟩)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown) :
    BackRestAt M sem E fz own G bs gh D σ g z y (B \ V) N l false σ₁ g₁ x₁ := by
  intro D' σ' x' hT hI hDσ hDy hfit hlw hlw' hmv hF₁ hd hout hout₁ hPr hgs hgs₁ hNs hHeap₁ hI₁
  cases hl
  cases hmv with
  | quiet hgg =>
  have hkeep' := hkeep
  obtain ⟨hpl, -, hpv, hbd, hsn, hpk⟩ := hkeep
  obtain ⟨pre, hbsq, hP, hPool, hTbl, hLib, -, -, zT, hFT⟩ := id hT
  obtain ⟨pre₁, hbs₁, hP₁⟩ := id hPr
  have hbs₂ := hbs₁
  rw [hbd] at hbs₂
  obtain rfl : pre₁ = pre := List.append_cancel_right (hbs₂.symm.trans hbsq)
  have hσ₂ : σ₂ = y.env.pool := by rw [hy]
  have hg₂e : g₂ = y.env.prod := by rw [hy]
  have hVe : V = y.env.free := by rw [hy]
  have hPe : P = y.env.priv := by rw [hy]
  have hqe : q = x'.env := by rw [hLib.env, hy]
  subst hσ₂ hg₂e hVe hPe hqe
  have hqy : x'.env = y.env.env := hLib.env
  rw [hqy] at hx hnb hg₂'
  have hBs : B \ y.env.free ⊆ x₁.seen := by
    rw [hsn]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hPc : Disjoint gh.Pc (y.env.pool.lk.dom ∪ y.env.pool.th.dom) :=
    Finset.disjoint_of_subset_right (fun m hm => by
      simp only [Finset.mem_union] at hm ⊢; tauto) hI.pcApart
  obtain ⟨C, hC, hCs⟩ := BackLib.split hLib hPc hI.libProd
  -- the tokens of the old threads stay
  have hmτ : Slot.thr s ∈ y.env.pool.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs)
  have hoo : g₂'.2 = y.env.prod.2 := by
    have h2 := hg₂'
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hmτ, Cfg.part_setThr] at h2
    obtain ⟨Ro, hRo, hjo⟩ := hI.libProd.take hmτ
    obtain ⟨Ro', hRo', hjo'⟩ := h2.take hmτ
    rw [Cfg.part_thr_of hs] at hjo
    rw [Function.update_self] at hjo'
    have eRo : Ro' = Ro := (hRo'.congr fun i hi =>
      Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).func hRo
    subst eRo
    exact snd_join_eq hjo' hjo rfl
  have hoo₁ : x₁.env.prod.2 = y.env.prod.2 := by rw [hx]; exact hoo
  obtain ⟨X'', hX'', zT'', hF''⟩ := env_out_fit H hbsq hP hP₁ hPool hTbl hLib ⟨zT, hFT⟩ hC hCs hI hI₁ hfit
    hF₁ hout (hg rfl) hHeap₁ hoo₁ hprod hbd
  rw [hx] at hX''
  have hXs : x'.pool.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p) := by
    rw [hLib.pool, hs]; rfl
  have hgX : BigJoin ((x'.pool.setThr s (κ b) (h', p.2)).part (E.part x'.env))
      (x'.pool.setThr s (κ b) (h', p.2)).slots X'' := by
    rw [hqy]
    exact prod_setThr_swap hs hXs hI.libProd hg₂' hLib.prod hC hX''
  have hsnd : ∀ (P : Finset 𝔸) (a b : Part 𝔸 W Fml), a.2 = b.2 →
      (stripTok P a).2 = (stripTok P b).2 := by
    intro P a b h
    obtain ⟨a0, a'⟩ := a
    obtain ⟨b0, b'⟩ := b
    simp only at h
    subst h
    rfl
  have hMv : Move sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') .quiet σ'
      (stripTok x'.priv X'') :=
    Move.quiet (hsnd _ _ _ (snd_join_eq hX'' hC hoo))
  have hF2 : FitsAt sem σ' (stripTok x'.priv X'') zT'' := by
    rw [hLib.priv]; exact hF''
  have hM : Mrg fz (y.env.pool.setThr s (κ b) (h', p.2)) σ gh.Pc
      (x'.pool.setThr s (κ b) (h', p.2)) :=
    ⟨orElse_insert_fst hLib.pool s _, hLib.tok, hLib.out, hLib.rest, hLib.lk, hLib.th⟩
  have hbsT : BStep M sem x'.pool s B N .quiet (x'.pool.setThr s (κ b) (h', p.2)) :=
    BStep.base hXs hnf hj hact hj' hdv hsN
  obtain ⟨D'', σ'', x'', hrel, hreach⟩ := env_out_core H hT hDy hzD hfit hout hI hd hx hpl hpv
    hpk hbd hBs hNs hPr hI₁ hbsT rfl hgX hMv hF2 (fun _ _ h1 h2 => ⟨h1, h2⟩) hM hnb
  exact ⟨D'', σ'', x'', hrel, fun _ => hreach, fun h => absurd h (by simp)⟩

private theorem run_clash {a b c : Part 𝔸 W Fml} (h : Join a b c) {s : 𝔸} {Q Q' : Fml}
    (ha : a.2.2.2.val s = some ⟨Q⟩) (hb : b.2.2.2.val s = some ⟨Q'⟩) : False := by
  have h1 := FMap.join_iff.1 (part_join_iff.1 h).2.2.2 s
  rw [ha, hb] at h1
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact Excl.not_cjoin hc

omit [NomSepAlg 𝔸 W] in
omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem stripTok_run_some {A : Finset 𝔸} {z : Part 𝔸 W Fml} {s : 𝔸} {Q : Fml}
    (h : (stripTok A z).2.2.2.val s = some ⟨Q⟩) : s ∉ A ∧ z.2.2.2.val s = some ⟨Q⟩ := by
  have e : (stripTok A z).2.2.2.val s = if s ∈ A then none else z.2.2.2.val s := rfl
  by_cases hs : s ∈ A
  · rw [e, ite_eq_left hs] at h; cases h
  · rw [e, ite_eq_right hs] at h; exact ⟨hs, h⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem FMap.without_union' {β : Type*} (m : FMap 𝔸 β) (A B : Finset 𝔸) :
    m.without (A ∪ B) = (m.without A).without B :=
  FMap.ext_val (funext fun a => by
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [FMap.without, hA, hB])

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem stripTok_union' (A B : Finset 𝔸) (g : Part 𝔸 W Fml) :
    stripTok (A ∪ B) g = stripTok B (stripTok A g) := by
  simp only [stripTok, FMap.without_union']

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem stripTok_comm (A B : Finset 𝔸) (g : Part 𝔸 W Fml) :
    stripTok A (stripTok B g) = stripTok B (stripTok A g) := by
  rw [← stripTok_union', ← stripTok_union', Finset.union_comm]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem bj_env_diff {X : Type u} {τ : Cfg 𝔸 S W Fml X} {a b e za zb : Part 𝔸 W Fml}
    (ha : BigJoin (τ.part a) τ.slots za) (hb : BigJoin (τ.part b) τ.slots zb) (he : Join a e b) :
    Join za e zb := by
  obtain ⟨R, hR, hj⟩ := Cfg.take_env ha
  obtain ⟨R', hR', hj'⟩ := Cfg.take_env hb
  obtain rfl : R' = R := hR'.func (Cfg.env_others hR)
  obtain ⟨u, hu, hzu⟩ := join_assoc he hj'
  obtain ⟨hf, hhf, hzf⟩ := join_assoc' hzu (join_comm hu)
  obtain rfl := join_func hhf hj
  exact hzf

private theorem markHeld_join_nocell {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (he : e.2.2.1 = emp) : Join (markHeld H a) e (markHeld H b) := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  rw [he] at j3
  have e3 : b.2.2.1 = a.2.2.1 := join_func j3 (join_emp _)
  refine part_join_iff.2 ⟨j1, j2, ?_, j4⟩
  show Join (a.2.2.1.mapOn H fun c => c.setHeld true) e.2.2.1 (b.2.2.1.mapOn H fun c => c.setHeld true)
  rw [he, e3]
  exact join_emp _

private theorem markHeld_cancel {H : Finset 𝔸} {u₁ d v : Part 𝔸 W Fml} (hj : Join u₁ d v)
    (he : markHeld H v = markHeld H u₁) : d = emp := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 hj
  have e1 : v.1 = u₁.1 := by
    have h := congrArg (fun q : Part 𝔸 W Fml => q.1) he
    exact h
  have e2 : v.2.1 = u₁.2.1 := by
    have h := congrArg (fun q : Part 𝔸 W Fml => q.2.1) he
    exact h
  have e3 : v.2.2.1.mapOn H (fun c => c.setHeld true) = u₁.2.2.1.mapOn H (fun c => c.setHeld true) :=
    congrArg (fun q : Part 𝔸 W Fml => q.2.2.1) he
  have e4 : v.2.2.2 = u₁.2.2.2 := by
    have h := congrArg (fun q : Part 𝔸 W Fml => q.2.2.2) he
    exact h
  rw [e1] at j1
  rw [e2] at j2
  rw [e4] at j4
  have h1 : d.1 = emp := join_cancel (join_comm j1) (join_comm (join_emp _))
  have h2 : d.2.1 = emp := join_cancel (join_comm j2) (join_comm (join_emp _))
  have h3 : d.2.2.1 = emp := FMap.cells_cancel j3 e3
  have h4 : d.2.2.2 = emp := join_cancel (join_comm j4) (join_comm (join_emp _))
  obtain ⟨p1, p2, p3, p4⟩ := d
  simp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem tkn_stripTok_sub (A : Finset 𝔸) (z : Part 𝔸 W Fml) : tkn (stripTok A z) ⊆ tkn z := by
  have key : ∀ {β : Type u} (m : FMap 𝔸 β) (a : 𝔸), a ∈ (m.without A).dom → a ∈ m.dom := by
    intro β m a h
    obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 h
    have hv' : (if a ∈ A then none else m.val a) = some v := hv
    split_ifs at hv'
    exact FMap.mem_dom_iff.2 ⟨v, hv'⟩
  intro a ha
  simp only [tkn, stripTok, Finset.mem_union] at ha ⊢
  rcases ha with (h | h) | h
  · exact Or.inl (Or.inl (key _ _ h))
  · exact Or.inl (Or.inr (key _ _ h))
  · exact Or.inr (key _ _ h)

private theorem stop_transfer {T T₁ : Tbl 𝔸 W Fml} {u u₁ gT gT' d e : Part 𝔸 W Fml} {H : Finset 𝔸}
    {s : 𝔸} {p : Part 𝔸 W Fml} {Q : Fml}
    (h : EAct sem T (markHeld H u) (.stop s p) T₁ (markHeld H u₁))
    (hd : Join d (runTok W s Q) e) (hs : Join u₁ e u) (ht : Join gT' e gT)
    (hdp : d = emp ∨ (Sub p (markHeld H u) → d = p)) :
    (T₁ = T.thIns s (Q, .stopped p) ∧ T.th.val s = some (Q, .running) ∧
      ∃ g₁T, Join g₁T (runTok W s Q) gT ∧ Join p gT' g₁T) ∨
    (T₁ = T ∧ T.th.val s = none ∧ Join gT' (runTok W s Q) gT) := by
  have hgQ : (markHeld H u).2.2.2.val s = some ⟨Q⟩ :=
    (runTok_sub (Sub.trans ⟨d, hd⟩ ⟨u₁, hs⟩) : u.2.2.2.val s = some ⟨Q⟩)
  have hrt : (runTok W s Q).2.2.1 = emp := rfl
  cases h with
  | stop _ Q₁ _ hj hth1 hta =>
    have hQ : (markHeld H u).2.2.2.val s = some ⟨Q₁⟩ := runTok_sub ⟨_, hj⟩
    obtain rfl : Q₁ = Q := by
      have h2 := hQ.symm.trans hgQ
      cases h2; rfl
    cases hta with
    | stop _ Q₂ _ hth2 hpq hjp =>
      have h3 := hth1.symm.trans hth2
      cases h3
      refine Or.inl ⟨rfl, hth1, ?_⟩
      have hdp' : d = p := by
        rcases hdp with hde | hsub
        · subst hde
          obtain rfl : e = runTok W s Q₁ := join_func hd (join_comm (join_emp _))
          have hm := markHeld_join_nocell (H := H) hs hrt
          obtain rfl := join_cancel hj hm
          exact (join_cancel hjp (join_comm (join_emp _))).symm
        · exact hsub (Sub.trans ⟨_, join_comm hjp⟩ ⟨_, join_comm hj⟩)
      subst hdp'
      obtain ⟨hf, hhf, hft⟩ := join_assoc' ht hd
      exact ⟨hf, hft, join_comm hhf⟩
  | gone _ Q₁ _ hj hth1 hpq =>
    have hQ : (markHeld H u).2.2.2.val s = some ⟨Q₁⟩ := runTok_sub ⟨_, hj⟩
    obtain rfl : Q₁ = Q := by
      have h2 := hQ.symm.trans hgQ
      cases h2; rfl
    refine Or.inr ⟨rfl, hth1, ?_⟩
    obtain ⟨v, hv, hvu⟩ := join_assoc' hs hd
    have hm := markHeld_join_nocell (H := H) hvu hrt
    have hde : d = emp := markHeld_cancel hv (join_cancel hm hj)
    subst hde
    obtain rfl : e = runTok W s Q₁ := join_func hd (join_comm (join_emp _))
    exact ht
  | node hpl _ => exact hpl.elim

private theorem env_stop_core (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₂' : Part 𝔸 W Fml} {s : 𝔸} {p d₀ e₀ : Part 𝔸 W Fml} {Q : Fml}
    (hl : LRel NoRes l (.node (.stop s p) : MvLbl 𝔸 W Fml Y))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (∅ \ y.env.free) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) y.env.pool ∧ Supports (↑s₀ : Set 𝔸) y.env.env ∧
      Disjoint (∅ ∩ y.env.free) s₀)
    (hsm : s ∈ y.env.pool.pool.dom) (htk : y.env.pool.tok.val s = some Q) (hpQ : p ∈ sem Q)
    (hd₀ : Join d₀ (runTok W s Q) e₀) (he₀ : Join g₂' e₀ y.env.prod) (hd₀p : d₀ = emp ∨ d₀ = p)
    (hd₀P : stripTok y.priv d₀ = d₀)
    (hx : x₁.env = ⟨σ₂', g₂', y.env.env, y.env.free \ ∅, y.env.priv⟩)
    (htgt : ∀ (U D₀ : Finset 𝔸) (x' : LibSt 𝔸 S W Fml Y E.Q),
      BackLib fz U gh.Pc D₀ σ y.env (E.part y.env.env) x' → σ.pool.val s = none → σ.tok.val s = none →
      ∃ (X' : Cfg 𝔸 S W Fml Y) (gX : Part 𝔸 W Fml),
        BStep M sem x'.pool s ∅ ∅ (.node (.stop s p)) X' ∧
        BigJoin (X'.part (E.part y.env.env)) X'.slots gX ∧ Mrg fz σ₂' σ gh.Pc X' ∧ Join gX e₀ x'.prod)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown) :
    BackRestAt M sem E fz own G bs gh D σ g z y (∅ \ y.env.free) ∅ l false σ₁ g₁ x₁ := by
  intro D' σ' x' hT hI hDσ hDy hfit hlw hlw' hmv hF₁ hd hout hout₁ hPr hgs hgs₁ hNs hHeap₁ hI₁
  cases hl
  obtain ⟨rfl, rfl⟩ := hg rfl
  obtain ⟨hpl, -, hpv, hbd, hsn, hpk⟩ := hkeep
  obtain ⟨pre, hbsq, hP, hPool, hTbl, hLib, -, -, zT, hFT⟩ := id hT
  have hqy : x'.env = y.env.env := hLib.env
  have hσs : σ.pool.val s = none := FMap.val_eq_none (Finset.disjoint_left.1 hI.libThr hsm)
  have hσt : σ.tok.val s = none :=
    FMap.val_eq_none fun h => Finset.disjoint_left.1 hI.libTok h (Finset.mem_union_left _ hsm)
  obtain ⟨X', gX, hbsT, hgX, hM, hgXe⟩ := htgt _ _ x' hLib hσs hσt
  set P := y.env.priv with hPdef
  set Hh := y.pool.lk.dom \ y.priv with hHh
  -- the source: the products before and after
  have hEx : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env = stripTok P g₂' := by
    show stripTok x₁.env.priv x₁.env.prod = _
    rw [hx]
  rw [hEx] at hprod
  have hj2 : Join x₁.prod (stripTok P e₀) y.prod := bj_env_diff hprod hI.prodOk (stripTok_join he₀)
  have hshx : x₁.shown = markHeld Hh (stripTok y.priv x₁.prod) := by
    show markHeld (x₁.pool.lk.dom \ x₁.priv) (stripTok x₁.priv x₁.prod) = _
    rw [hpl, hpv]
  -- the run token of `s` in the part shown
  have hrun : ∃ Q₁, y.shown.2.2.2.val s = some ⟨Q₁⟩ := by
    cases hmv with
    | node hea _ =>
      cases hea with
      | stop _ Q₁ _ hj _ _ => exact ⟨Q₁, runTok_sub ⟨_, hj⟩⟩
      | gone _ Q₁ _ hj _ _ => exact ⟨Q₁, runTok_sub ⟨_, hj⟩⟩
      | node hpl _ => exact hpl.elim
  obtain ⟨Q₁, hQ₁⟩ := hrun
  obtain ⟨hsy, hQy⟩ := stripTok_run_some (A := y.priv) (z := y.prod) hQ₁
  have hstk : s ∈ tkn y.prod := by
    simp only [tkn, Finset.mem_union]
    exact Or.inr (FMap.mem_dom_of_eq_some hQy)
  have hsPc : s ∉ gh.Pc := fun h => Finset.disjoint_left.1 hI.tsEnv hstk (Finset.mem_union_left _ h)
  have hsP : s ∉ P := fun h => Finset.disjoint_left.1 hI.tsEnv hstk (Finset.mem_union_right _ h)
  have hEQ : (stripTok P y.env.prod).2.2.2.val s = some ⟨Q⟩ := by
    rw [stripTok_run_of hsP]
    exact Cfg.tok_whole hI.libProd htk
  have hpark2 : s ∉ y.park.2.2.2.dom := by
    intro h
    obtain ⟨⟨Qp⟩, hQp⟩ := FMap.mem_dom_iff.1 h
    obtain ⟨r₀, hr₀⟩ := hI.parkRest
    obtain ⟨R, hR, hjR⟩ := Cfg.take_env hI.prodOk
    obtain ⟨R', -, hR'⟩ := hR.take (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩)
    have h1 : R.2.2.2.val s = some ⟨Qp⟩ := run_mono (Sub.trans ⟨r₀, hr₀⟩ ⟨R', join_comm hR'⟩) hQp
    exact run_clash hjR hEQ h1
  have hpark : s ∉ y.park.2.1.dom := fun h => hpark2 (hI.deadRun s h)
  have hnot : s ∉ (bdPerm pre • y.pool).th.dom := by
    intro h
    have h' : s ∈ y.pool.th.dom.map (bdPerm pre).toEmbedding := h
    obtain ⟨n, hn, hnt⟩ := Finset.mem_map.1 h'
    have hs : Supports (↑y.seen : Set 𝔸) y.pool.th := fun π hπ =>
      congrArg (fun c : Cfg 𝔸 S W Fml Y => c.th) (hI.seenPool π hπ)
    have hfix : bdPerm pre n = n := hP.fix (FMap.dom_subset_of_supports hs hn)
      (fun hw => Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_right _ hn) hw)
    have hnt' : n = s := hfix.symm.trans hnt
    subst hnt'
    by_cases hp' : n ∈ y.priv
    · exact hsy hp'
    · exact hpark2 (hI.cpRun n hn hp')
  have hth' : σ'.th.val s = σ.th.val s := by
    rw [hTbl.th s, ite_eq_right hnot, ite_eq_right (not_or.2 ⟨hsPc, hpark⟩)]
  -- the part lost
  have hde : Join (stripTok P d₀) (runTok W s Q) (stripTok P e₀) := by
    have h := stripTok_join (P := P) hd₀
    rwa [stripTok_runTok hsP] at h
  have hd₀y : stripTok y.priv (stripTok P d₀) = stripTok P d₀ := by rw [stripTok_comm, hd₀P]
  have hey : stripTok y.priv (stripTok P e₀) = stripTok P e₀ := by
    have h := stripTok_join (P := y.priv) hde
    rw [hd₀y, stripTok_runTok hsy] at h
    exact join_func h hde
  have hj3 : Join (stripTok y.priv x₁.prod) (stripTok P e₀) (stripTok y.priv y.prod) := by
    have h := stripTok_join (P := y.priv) hj2
    rwa [hey] at h
  have hePc : stripTok gh.Pc (stripTok P e₀) = stripTok P e₀ := by
    apply stripTok_eq_of_disjoint
    obtain ⟨R, -, hjR⟩ := Cfg.take_env hI.prodOk
    have h1 : tkn (stripTok P e₀) ⊆ tkn y.prod :=
      (tkn_subset_of_join (join_comm (stripTok_join (P := P) he₀))).trans (tkn_subset_of_join hjR)
    exact Finset.disjoint_of_subset_left h1
      (Finset.disjoint_of_subset_right Finset.subset_union_left hI.tsEnv)
  have hT2 : Join (stripTok x'.priv gX) (stripTok P e₀) (stripTok x'.priv x'.prod) := by
    have h1 : stripTok x'.priv e₀ = stripTok P e₀ := by rw [hLib.priv, stripTok_union', hePc]
    have h := stripTok_join (P := x'.priv) hgXe
    rwa [h1] at h
  have hdp : stripTok P d₀ = emp ∨
      (Sub p (markHeld Hh (stripTok y.priv y.prod)) → stripTok P d₀ = p) := by
    rcases hd₀p with h0 | h0
    · left
      rw [h0]
      exact stripTok_eq_of_disjoint (by
        simp only [tkn, Finset.disjoint_union_left]
        exact ⟨⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩,
          Finset.disjoint_empty_left _⟩)
    · right
      intro hsub
      rw [h0]
      apply stripTok_eq_of_disjoint
      obtain ⟨r, hr⟩ := hsub
      have h0 : tkn p ⊆ tkn (markHeld Hh (stripTok y.priv y.prod)) := tkn_subset_of_join (join_comm hr)
      exact Finset.disjoint_of_subset_left (h0.trans (tkn_stripTok_sub _ _))
        (Finset.disjoint_of_subset_right Finset.subset_union_right hI.tsEnv)
  have hgX' : BigJoin (X'.part (E.part x'.env)) X'.slots gX := by rw [hqy]; exact hgX
  cases hmv with
  | node hea hnw =>
  have hea2 := hea
  rw [hshx] at hea2
  rcases stop_transfer hea2 hde hj3 hT2 hdp with ⟨rfl, hrun, g₁T, h1, h2⟩ | ⟨rfl, hnone, ht⟩
  · have hσ'r : σ'.th.val s = some (Q, .running) := hth'.trans hrun
    obtain ⟨zT'', hF''⟩ := fits_stop_tgt hFT hσ'r hpQ h1 h2
    have hea' : EAct sem σ'.toTbl ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (.stop s p)
        (σ'.toTbl.thIns s (Q, .stopped p)) (stripTok x'.priv gX) :=
      EAct.stop s Q p h1 hσ'r (TAct.stop s Q p hσ'r hpQ h2)
    have hMv : Move sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (.node (.stop s p))
        (σ'.withTbl (σ'.toTbl.thIns s (Q, .stopped p))) (stripTok x'.priv gX) :=
      Move.node hea' (Finset.disjoint_empty_left _)
    have hdom : (σ.withTbl (σ.toTbl.thIns s (Q, .stopped p))).th.dom = σ.th.dom := by
      show (σ.th.insert s _).dom = σ.th.dom
      rw [FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hrun)]
    have hM₁ : Mrg fz σ₂' (σ.withTbl (σ.toTbl.thIns s (Q, .stopped p))) gh.Pc X' := by
      refine ⟨hM.pool, hM.tok, hM.out, hM.rest, hM.lk, fun a => ?_⟩
      rw [hM.th a]
      by_cases ha : a ∈ gh.Pc
      · have has : a ≠ s := fun h => hsPc (h ▸ ha)
        rw [ite_eq_left ha, ite_eq_left ha]
        exact (FMap.val_insert_of_ne _ has _).symm
      · rw [ite_eq_right ha, ite_eq_right ha]
    have hPT : ∀ pre₀ : List (𝔸 × 𝔸), bs = pre₀ ++ y.bound →
        BackPool (bdPerm pre₀) σ y σ' → BackTbl (bdPerm pre₀) gh.Pc σ y σ' →
        BackPool (bdPerm pre₀) (σ.withTbl (σ.toTbl.thIns s (Q, .stopped p))) y
          (σ'.withTbl (σ'.toTbl.thIns s (Q, .stopped p))) ∧
        BackTbl (bdPerm pre₀) gh.Pc (σ.withTbl (σ.toTbl.thIns s (Q, .stopped p))) y
          (σ'.withTbl (σ'.toTbl.thIns s (Q, .stopped p))) := by
      intro pre₀ hb₀ hPo hTb
      obtain rfl : pre₀ = pre := List.append_cancel_right (hb₀.symm.trans hbsq)
      refine ⟨⟨hPo.pool, hPo.tok, hPo.out, by rw [hdom]; exact hPo.rest⟩, ⟨hTb.lk, fun a => ?_⟩⟩
      by_cases has : a = s
      · rw [has]
        show (σ'.th.insert s _).val s = _
        rw [FMap.val_insert_self, ite_eq_right hnot, ite_eq_right (not_or.2 ⟨hsPc, hpark⟩)]
        exact (FMap.val_insert_self _ _ _).symm
      · have e2 : (σ.withTbl (σ.toTbl.thIns s (Q, .stopped p))).th.val a = σ.th.val a :=
          FMap.val_insert_of_ne _ has _
        show (σ'.th.insert s _).val a = _
        rw [FMap.val_insert_of_ne _ has, hTb.th a, hdom, e2]
    obtain ⟨D'', σ'', x'', hrel, hreach⟩ := env_out_core H hT hDy hzD hfit hout hI (by simp) hx hpl
      hpv hpk hbd (by simp) hNs hPr hI₁ hbsT rfl hgX' hMv hF'' hPT hM₁ hnb
    exact ⟨D'', σ'', x'', hrel, fun _ => hreach, fun h => absurd h (by simp)⟩
  · have hσ'n : σ'.th.val s = none := hth'.trans hnone
    obtain ⟨zT'', hF''⟩ := fits_gone_tgt hFT hσ'n ht
    have hea' : EAct sem σ'.toTbl ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (.stop s p) σ'.toTbl
        (stripTok x'.priv gX) := EAct.gone s Q p ht hσ'n hpQ
    have hMv : Move sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (.node (.stop s p))
        (σ'.withTbl σ'.toTbl) (stripTok x'.priv gX) := Move.node hea' (Finset.disjoint_empty_left _)
    obtain ⟨D'', σ'', x'', hrel, hreach⟩ := env_out_core H hT hDy hzD hfit hout hI (by simp) hx hpl
      hpv hpk hbd (by simp) hNs hPr hI₁ hbsT rfl hgX' hMv hF'' (fun _ _ h1 h2 => ⟨h1, h2⟩) hM hnb
    exact ⟨D'', σ'', x'', hrel, fun _ => hreach, fun h => absurd h (by simp)⟩

private theorem back_env_out_stop (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {σ₂ : Cfg 𝔸 S W Fml Y} {g₂ g₂' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {V P : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (hl : LRel NoRes l (.node (.stop s p) : MvLbl 𝔸 W Fml Y)) (hy : y.env = ⟨σ₂, g₂, q, V, P⟩)
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (∅ \ V) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (∅ ∩ V) s₀)
    (hs : σ₂.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htk : σ₂.tok.val s = some Q) (hp : p ∈ sem Q)
    (hg₂' : BigJoin (((σ₂.dropThr s).dropTok s).part (E.part q)) ((σ₂.dropThr s).dropTok s).slots g₂')
    (hx : x₁.env = ⟨(σ₂.dropThr s).dropTok s, g₂', q, V \ ∅, P⟩)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok y.priv p = p) :
    BackRestAt M sem E fz own G bs gh D σ g z y (∅ \ V) ∅ l false σ₁ g₁ x₁ := by
  have hσ₂ : σ₂ = y.env.pool := by rw [hy]
  have hg₂e : g₂ = y.env.prod := by rw [hy]
  have hVe : V = y.env.free := by rw [hy]
  have hPe : P = y.env.priv := by rw [hy]
  have hqe : q = y.env.env := by rw [hy]
  subst hσ₂ hg₂e hVe hPe hqe
  have hsm := FMap.mem_dom_of_eq_some hs
  intro D' σ' x' hT hI hDσ hDy hfit hlw hlw' hmv hF₁ hd hout hout₁ hPr hgs hgs₁ hNs hHeap₁ hI₁
  have hXs : ∀ (U D₀ : Finset 𝔸) (x' : LibSt 𝔸 S W Fml Y E.Q),
      BackLib fz U gh.Pc D₀ σ y.env (E.part y.env.env) x' → σ.pool.val s = none →
      x'.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) := by
    intro U D₀ x' hLib hσs
    rw [hLib.pool, hs]
    rfl
  have hXt : ∀ (U D₀ : Finset 𝔸) (x' : LibSt 𝔸 S W Fml Y E.Q),
      BackLib fz U gh.Pc D₀ σ y.env (E.part y.env.env) x' → x'.pool.tok.val s = some Q := by
    intro U D₀ x' hLib
    rw [hLib.tok, htk]
    rfl
  obtain ⟨Eo, hpE, hEo, hbjE⟩ := Cfg.prod_stop_out hI.libProd hs htk
  obtain rfl := hg₂'.func hbjE
  obtain ⟨u, hu, hEu⟩ := join_assoc hEo (join_comm hpE)
  have hl' : l = .node (.stop s p) := by cases hl; rfl
  refine env_stop_core H hl hprod hkeep hnb hsm htk hp (join_comm hu) hEu (Or.inr rfl)
    (hstp s p hl') hx (fun U D₀ x' hLib hσs hσt => ?_) hzD hg D' σ' x' hT hI hDσ hDy hfit hlw hlw'
    hmv hF₁ hd hout hout₁ hPr hgs hgs₁ hNs hHeap₁ hI₁
  have hXs' := hXs U D₀ x' hLib hσs
  have hXt' := hXt U D₀ x' hLib
  obtain ⟨Ex, hpx, hEx, hbjx⟩ := Cfg.prod_stop_out hLib.prod hXs' hXt'
  obtain ⟨u', hu', hEu'⟩ := join_assoc hEx (join_comm hpx)
  obtain rfl : u' = u := join_func hu' hu
  refine ⟨_, _, BStep.stop hXs' hXt' hp, hbjx, ⟨orElse_erase_fst hLib.pool (by rw [hσs]; rfl),
    orElse_erase_fst hLib.tok hσt, hLib.out, hLib.rest, hLib.lk, hLib.th⟩, hEu'⟩

private theorem back_env_out_stopRest (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {σ₂ : Cfg 𝔸 S W Fml Y} {g₂ g₂' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {V P : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (hl : LRel NoRes l (.node (.stop s p) : MvLbl 𝔸 W Fml Y)) (hy : y.env = ⟨σ₂, g₂, q, V, P⟩)
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (∅ \ V) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (∅ ∩ V) s₀)
    (hs : σ₂.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htk : σ₂.tok.val s = some Q) (hp : p ∈ sem Q) {r' : Part 𝔸 W Fml}
    (hr : Join p σ₂.rest r')
    (hg₂' : BigJoin ((((σ₂.dropThr s).setRest r').dropTok s).part (E.part q))
      (((σ₂.dropThr s).setRest r').dropTok s).slots g₂')
    (hx : x₁.env = ⟨((σ₂.dropThr s).setRest r').dropTok s, g₂', q, V \ ∅, P⟩)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown) :
    BackRestAt M sem E fz own G bs gh D σ g z y (∅ \ V) ∅ l false σ₁ g₁ x₁ := by
  have hσ₂ : σ₂ = y.env.pool := by rw [hy]
  have hg₂e : g₂ = y.env.prod := by rw [hy]
  have hVe : V = y.env.free := by rw [hy]
  have hPe : P = y.env.priv := by rw [hy]
  have hqe : q = y.env.env := by rw [hy]
  subst hσ₂ hg₂e hVe hPe hqe
  have hsm := FMap.mem_dom_of_eq_some hs
  intro D' σ' x' hT hI hDσ hDy hfit hlw hlw' hmv hF₁ hd hout hout₁ hPr hgs hgs₁ hNs hHeap₁ hI₁
  have hXs : ∀ (U D₀ : Finset 𝔸) (x' : LibSt 𝔸 S W Fml Y E.Q),
      BackLib fz U gh.Pc D₀ σ y.env (E.part y.env.env) x' → σ.pool.val s = none →
      x'.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) := by
    intro U D₀ x' hLib hσs
    rw [hLib.pool, hs]
    rfl
  have hXt : ∀ (U D₀ : Finset 𝔸) (x' : LibSt 𝔸 S W Fml Y E.Q),
      BackLib fz U gh.Pc D₀ σ y.env (E.part y.env.env) x' → x'.pool.tok.val s = some Q := by
    intro U D₀ x' hLib
    rw [hLib.tok, htk]
    rfl
  obtain ⟨r₂, hr₂, hbjE⟩ := Cfg.prod_stopRest hI.libProd hs htk
  obtain rfl := join_func hr₂ hr
  obtain rfl := hg₂'.func hbjE
  have hemp : stripTok y.priv (emp : Part 𝔸 W Fml) = emp := stripTok_eq_of_disjoint (by
    simp only [tkn, Finset.disjoint_union_left]
    exact ⟨⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩,
      Finset.disjoint_empty_left _⟩)
  refine env_stop_core H hl hprod hkeep hnb hsm htk hp (join_comm (join_emp _))
    (join_runTok_erase (Cfg.tok_whole hI.libProd htk)) (Or.inl rfl) hemp hx
    (fun U D₀ x' hLib hσs hσt => ?_) hzD hg D' σ' x' hT hI hDσ hDy hfit hlw hlw'
    hmv hF₁ hd hout hout₁ hPr hgs hgs₁ hNs hHeap₁ hI₁
  have hXs' := hXs U D₀ x' hLib hσs
  have hXt' := hXt U D₀ x' hLib
  obtain ⟨r₃, hr₃, hbjx⟩ := Cfg.prod_stopRest hLib.prod hXs' hXt'
  obtain ⟨hf, hhf, hfr⟩ := join_assoc' hr₃ hLib.rest
  obtain rfl := join_func hhf hr₂
  refine ⟨_, _, BStep.stopRest hXs' hXt' hp hr₃, hbjx, ⟨orElse_erase_fst hLib.pool (by rw [hσs]; rfl),
    orElse_erase_fst hLib.tok hσt, hLib.out, hfr, hLib.lk, hLib.th⟩,
    join_runTok_erase (Cfg.tok_whole hLib.prod hXt')⟩

private def TokEq (m : 𝔸) (a b : Part 𝔸 W Fml) : Prop :=
  a.2.1.val m = b.2.1.val m ∧ a.2.2.1.val m = b.2.2.1.val m ∧ a.2.2.2.val m = b.2.2.2.val m

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem TokEq.symm {m : 𝔸} {a b : Part 𝔸 W Fml} (h : TokEq m a b) : TokEq m b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem TokEq.trans {m : 𝔸} {a b c : Part 𝔸 W Fml} (h : TokEq m a b) (h' : TokEq m b c) :
    TokEq m a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

private theorem join_tokEq {a b c : Part 𝔸 W Fml} {m : 𝔸} (h : Join a b c) (hm : m ∉ tkn b) :
    TokEq m a c := by
  simp only [tkn, Finset.mem_union, not_or] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  exact ⟨(FMap.join_val_right_none h.2.1 (FMap.val_eq_none h1)).symm,
    (FMap.join_val_right_none h.2.2.1 (FMap.val_eq_none h2)).symm,
    (FMap.join_val_right_none h.2.2.2 (FMap.val_eq_none h3)).symm⟩

private def Lbl.gv : SSA.Pool.Lbl 𝔸 W Fml → Part 𝔸 W Fml
  | .stop _ p => p
  | .join _ p => p
  | .newlock _ _ r => r
  | .acquire _ r => r
  | .release _ r => r
  | .destroy _ r => r
  | _ => emp

private theorem _root_.SSA.Pool.TAct.strip {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {P : Finset 𝔸}
    (h : TAct sem T p l T' p') (hn : (Lbl.ent l) ∉ P) (hg : Disjoint (tkn (Lbl.gv l)) P) :
    TAct sem T (stripTok P p) l T' (stripTok P p') := by
  have hc : ∀ c : LCell Fml, stripTok P (cell W (Lbl.ent l) c) = cell W (Lbl.ent l) c := fun c =>
    stripTok_eq_of_disjoint (Finset.disjoint_of_subset_left (tkn_cell _ _)
      (Finset.disjoint_singleton_left.2 hn))
  have hh : ∀ Q : Fml, stripTok P (hdl W (Lbl.ent l) Q) = hdl W (Lbl.ent l) Q := fun Q =>
    stripTok_eq_of_disjoint (Finset.disjoint_of_subset_left (tkn_hdl _ _)
      (Finset.disjoint_singleton_left.2 hn))
  have hq := stripTok_eq_of_disjoint hg
  cases h with
  | fork a Q ha hj =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have := stripTok_join (P := P) hj
    rw [hh] at this
    exact .fork a Q ha this
  | stop a Q pq ha hpq hj =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have := stripTok_join (P := P) hj
    rw [hq] at this
    exact .stop a Q pq ha hpq this
  | join a Q pq hj ha hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := stripTok_join (P := P) hj
    have h2 := stripTok_join (P := P) hj'
    rw [hh] at h1
    rw [hq] at h2
    exact .join a Q pq h1 ha h2
  | detach a Q e hj hQ ha he =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := stripTok_join (P := P) hj
    rw [hh] at h1
    exact .detach a Q e h1 hQ ha he
  | newlock ℓ R pR hP hl hpR hj hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := stripTok_join (P := P) hj
    have h2 := stripTok_join (P := P) hj'
    rw [hq] at h1
    rw [hc] at h2
    exact .newlock ℓ R pR hP hl hpR h1 h2
  | acquire ℓ cl r hh' hj hl hj₁ hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := stripTok_join (P := P) hj
    have h2 := stripTok_join (P := P) hj₁
    have h3 := stripTok_join (P := P) hj'
    rw [hc] at h1 h2
    rw [hq] at h3
    exact .acquire ℓ cl r hh' h1 hl h2 h3
  | release ℓ cl pR hh' hj hl hpR hj₀ hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := stripTok_join (P := P) hj
    have h2 := stripTok_join (P := P) hj₀
    have h3 := stripTok_join (P := P) hj'
    rw [hc] at h1 h3
    rw [hq] at h2
    exact .release ℓ cl pR hh' h1 hl hpR h2 h3
  | destroy ℓ R r hj hl hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hq
    have h1 := stripTok_join (P := P) hj
    have h2 := stripTok_join (P := P) hj'
    rw [hc] at h1
    rw [hq] at h2
    exact .destroy ℓ R r h1 hl h2

private theorem _root_.SSA.Pool.TAct.tokEq {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {m : 𝔸}
    (h : TAct sem T p l T' p') (hn : m ≠ (Lbl.ent l)) (hg : m ∉ tkn (Lbl.gv l)) : TokEq m p' p := by
  have hc : ∀ c : LCell Fml, m ∉ tkn (cell W (Lbl.ent l) c) := fun c => by
    exact fun h => hn (Finset.mem_singleton.1 (tkn_cell _ _ h))
  have hh : ∀ Q : Fml, m ∉ tkn (hdl W (Lbl.ent l) Q) := fun Q => by
    exact fun h => hn (Finset.mem_singleton.1 (tkn_hdl _ _ h))
  cases h with
  | fork a Q ha hj =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (join_tokEq hj (hh Q)).symm
  | stop a Q pq ha hpq hj =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact join_tokEq (join_comm hj) hg
  | join a Q pq hj ha hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (join_tokEq hj' hg).symm.trans (join_tokEq hj (hh Q))
  | detach a Q e hj hQ ha he =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact join_tokEq hj (hh Q)
  | newlock ℓ R pR hP hl hpR hj hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (join_tokEq hj' (hc _)).symm.trans (join_tokEq (join_comm hj) hg)
  | acquire ℓ cl r hh' hj hl hj₁ hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (join_tokEq hj' hg).symm.trans ((join_tokEq hj₁ (hc _)).symm.trans (join_tokEq hj (hc _)))
  | release ℓ cl pR hh' hj hl hpR hj₀ hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (join_tokEq hj' (hc _)).symm.trans
      ((join_tokEq (join_comm hj₀) hg).trans (join_tokEq hj (hc _)))
  | destroy ℓ R r hj hl hj' =>
    simp only [Lbl.ent, Lbl.gv] at hc hh hg
    exact (join_tokEq hj' hg).symm.trans (join_tokEq hj (hc _))

private def FMap.pick {β : Type*} (P : Finset 𝔸) (m₁ m₂ : FMap 𝔸 β) : FMap 𝔸 β :=
  ⟨m₁.dom.filter (· ∈ P) ∪ m₂.dom.filter (· ∉ P), fun a => if a ∈ P then m₁.val a else m₂.val a,
    fun a => by
      by_cases ha : a ∈ P <;> simp [ha, m₁.hdom, m₂.hdom]⟩

omit [Infinite 𝔸] in
private theorem FMap.pick_val {β : Type*} (P : Finset 𝔸) (m₁ m₂ : FMap 𝔸 β) (a : 𝔸) :
    (FMap.pick P m₁ m₂).val a = if a ∈ P then m₁.val a else m₂.val a := rfl

private theorem unstrip_join {a b c X : Part 𝔸 W Fml} {P : Finset 𝔸}
    (h : Join (stripTok P a) (stripTok P b) c)
    (hX : ∀ m ∈ P, OJoin (a.2.1.val m) (b.2.1.val m) (X.2.1.val m) ∧
      OJoin (a.2.2.1.val m) (b.2.2.1.val m) (X.2.2.1.val m) ∧
      OJoin (a.2.2.2.val m) (b.2.2.2.val m) (X.2.2.2.val m)) :
    ∃ c', Join a b c' ∧ stripTok P c' = c := by
  refine ⟨(c.1, FMap.pick P X.2.1 c.2.1, FMap.pick P X.2.2.1 c.2.2.1, FMap.pick P X.2.2.2 c.2.2.2),
    ⟨h.1, fun m => ?_, fun m => ?_, fun m => ?_⟩, ?_⟩
  · by_cases hm : m ∈ P
    · rw [FMap.pick_val, ite_eq_left hm]; exact (hX m hm).1
    · have := h.2.1 m
      simp only [stripTok, FMap.without, hm, ite_false] at this
      rw [FMap.pick_val, ite_eq_right hm]; exact this
  · by_cases hm : m ∈ P
    · rw [FMap.pick_val, ite_eq_left hm]; exact (hX m hm).2.1
    · have := h.2.2.1 m
      simp only [stripTok, FMap.without, hm, ite_false] at this
      rw [FMap.pick_val, ite_eq_right hm]; exact this
  · by_cases hm : m ∈ P
    · rw [FMap.pick_val, ite_eq_left hm]; exact (hX m hm).2.2
    · have := h.2.2.2 m
      simp only [stripTok, FMap.without, hm, ite_false] at this
      rw [FMap.pick_val, ite_eq_right hm]; exact this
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

private theorem hdl_clash {a b : Excl Fml} {z : Option (Excl Fml)} (h : OJoin (some a) (some b) z) :
    False := by
  obtain ⟨d, hj, -⟩ := OJoin.some_some_iff.1 h
  exact Excl.not_cjoin hj

private theorem held_sub {a b : Part 𝔸 W Fml} {n : 𝔸} {c : LCell Fml} (h : Sub a b)
    (ha : a.2.2.1.val n = some c) (hc : c.held = true) :
    ∃ c', b.2.2.1.val n = some c' ∧ c'.held = true := by
  obtain ⟨r, hr⟩ := h
  have := cells_at (join_comm hr) n
  rw [ha] at this
  exact held_of_ojoin this hc

private theorem hdl_sub' {a b : Part 𝔸 W Fml} {n : 𝔸} {e : Excl Fml} (h : Sub a b)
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

private def Lbl.isLk : SSA.Pool.Lbl 𝔸 W Fml → Bool
  | .newlock _ _ _ => true
  | .acquire _ _ => true
  | .release _ _ => true
  | .destroy _ _ => true
  | _ => false

private theorem _root_.SSA.Pool.TAct.tbl_eq {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') :
    (∀ m, ¬ (m = (Lbl.ent l) ∧ (Lbl.isLk l) = true) → T'.lk.val m = T.lk.val m) ∧
      (∀ m, ¬ (m = (Lbl.ent l) ∧ (Lbl.isLk l) = false) → T'.th.val m = T.th.val m) := by
  cases h <;>
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩ <;>
    simp_all [Lbl.ent, Lbl.isLk, Tbl.thIns, Tbl.thDel, Tbl.lkIns, Tbl.lkDel]

private theorem _root_.SSA.Pool.TAct.ent_mem {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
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

private theorem _root_.SSA.Pool.TAct.retable {T T' T₂ : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.TAct.fit_frame {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z a b a' : Part 𝔸 W Fml}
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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.NodeOf.bind {X X' : Type u} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') (f : X → Tree (thrSigF 𝔸 Fml S).R X') :
    NodeOf (Tree.bind c f) l B N (Tree.bind c' f) := by
  cases h <;> rw [Tree.bind_node] <;> constructor

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem LzSt.shown_hdl {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸} (h : n ∉ x.priv) :
    x.shown.2.1.val n = x.prod.2.1.val n := by
  show (if n ∈ x.priv then none else x.prod.2.1.val n) = _
  rw [ite_eq_right h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem LzSt.shown_cell_out {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    (h1 : n ∉ x.pool.lk.dom) (h2 : n ∉ x.priv) :
    x.shown.2.2.1.val n = x.prod.2.2.1.val n := by
  show (if n ∈ x.pool.lk.dom \ x.priv then
    (if n ∈ x.priv then none else x.prod.2.2.1.val n).map (fun c => c.setHeld true)
    else if n ∈ x.priv then none else x.prod.2.2.1.val n) = _
  rw [ite_eq_right (fun h => h1 (Finset.mem_sdiff.1 h).1), ite_eq_right h2]

private theorem BackInv.park_sub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : Sub x.park x.prod := by
  obtain ⟨r₀, hr₀⟩ := hI.parkRest
  obtain ⟨Y₀, -, hY₀⟩ := hI.prodOk.take Cfg.rest_mem_slots
  exact Sub.trans ⟨r₀, hr₀⟩ ⟨Y₀, join_comm hY₀⟩

private theorem BackInv.fix_own {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) :
    (∀ ℓ, (bdPerm pre • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (bdPerm pre • ·)) ∧
      (∀ a, (bdPerm pre • x.pool).th.val a = (x.pool.th.val a).map (bdPerm pre • ·)) := by
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 hI.seenPool).1
  exact ⟨FMap.smul_val_fix fun ℓ hℓ => hP.fix (FMap.dom_subset_of_supports hTsupp.1 hℓ)
      (Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_left _ hℓ)),
    FMap.smul_val_fix fun a ha => hP.fix (FMap.dom_subset_of_supports hTsupp.2 ha)
      (Finset.disjoint_left.1 hI.ownWait (Finset.mem_union_right _ ha))⟩

private theorem _root_.SSA.Pool.TAct.th_ent_none {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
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

private theorem _root_.SSA.Pool.TAct.th_ent_mem {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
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

private theorem cell_fml_of_join {a b c : Part 𝔸 W Fml} {n : 𝔸} {cl : LCell Fml} (h : Join a b c)
    (ha : a.2.2.1.val n = some cl) : ∃ c', c.2.2.1.val n = some c' ∧ c'.fml = cl.fml := by
  have h1 := cells_at h n
  rw [ha] at h1
  cases hb : b.2.2.1.val n with
  | none => rw [hb] at h1; exact ⟨cl, OJoin.none_right_iff.1 h1, rfl⟩
  | some d =>
    rw [hb] at h1
    obtain ⟨c', hj, e⟩ := OJoin.some_some_iff.1 h1
    obtain ⟨-, h2, -, -, -⟩ := LCell.cjoin_iff.1 hj
    exact ⟨c', e, h2⟩

private theorem cell_fml_of_sub {a c : Part 𝔸 W Fml} {n : 𝔸} {cl : LCell Fml} (h : Sub a c)
    (ha : a.2.2.1.val n = some cl) : ∃ c', c.2.2.1.val n = some c' ∧ c'.fml = cl.fml := by
  obtain ⟨r, hr⟩ := h
  exact cell_fml_of_join (join_comm hr) ha

private theorem cell_fml_of_cell {a c : Part 𝔸 W Fml} {n : 𝔸} {cl : LCell Fml}
    (h : Join a (cell W n cl) c) : ∃ c', c.2.2.1.val n = some c' ∧ c'.fml = cl.fml :=
  cell_fml_of_sub (Sub.of_join_right h) (FMap.val_single_self n _)

private theorem hdl_sub_eq {a b : Part 𝔸 W Fml} {n : 𝔸} {e : Excl Fml} (h : Sub a b)
    (ha : a.2.1.val n = some e) : b.2.1.val n = some e := by
  obtain ⟨r, hr⟩ := h
  have h1 := FMap.join_iff.1 (part_join_iff.1 hr).2.1 n
  rw [ha] at h1
  cases hrn : r.2.1.val n with
  | none => rw [hrn] at h1; exact OJoin.none_left_iff.1 h1
  | some x => rw [hrn] at h1; exact (hdl_clash h1).elim

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem mem_tkn_stripTok {P : Finset 𝔸} {q : Part 𝔸 W Fml} {m : 𝔸} (h : m ∈ tkn q)
    (hm : m ∉ P) : m ∈ tkn (stripTok P q) := by
  have e : ∀ {β : Type u} (f : FMap 𝔸 β), m ∈ f.dom → m ∈ (f.without P).dom := by
    intro β f hf
    obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hf
    refine FMap.mem_dom_iff.2 ⟨v, ?_⟩
    show (if m ∈ P then none else f.val m) = _
    rw [ite_eq_right hm, hv]
  simp only [tkn, Finset.mem_union] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (e _ h))
  · exact Or.inl (Or.inr (e _ h))
  · exact Or.inr (e _ h)

private theorem _root_.SSA.Pool.TAct.ent_tkn {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hmade : l.made = ∅) (hpl : l.plain) : (Lbl.ent l) ∈ tkn p := by
  have hh : ∀ (a : 𝔸) (Q : Fml), a ∈ tkn (hdl W a Q) := fun a Q => by
    simp [tkn, hdl, FMap.dom_single]
  have hc : ∀ (a : 𝔸) (c : LCell Fml), a ∈ tkn (cell W a c) := fun a c => by
    simp [tkn, cell, FMap.dom_single]
  cases h with
  | fork => simp [Lbl.made] at hmade
  | newlock => simp [Lbl.made] at hmade
  | stop => exact hpl.elim
  | join a Q pq hj => exact tkn_subset_of_join (join_comm hj) (hh a Q)
  | detach a Q e hj => exact tkn_subset_of_join (join_comm hj) (hh a Q)
  | acquire ℓ cl r hh' hj => exact tkn_subset_of_join (join_comm hj) (hc ℓ cl)
  | release ℓ cl pR hh' hj => exact tkn_subset_of_join (join_comm hj) (hc ℓ cl)
  | destroy ℓ R r hj => exact tkn_subset_of_join (join_comm hj) (hc ℓ _)

private theorem _root_.SSA.Pool.TAct.src {T₀ T₀' T T' : Tbl 𝔸 W Fml} {p p' g g₁ : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h₀ : TAct sem T₀ p l T₀' p') (h : TAct sem T g l T' g₁) (hmade : l.made = ∅) (hpl : l.plain)
    (hh : ∀ Q Q', p.2.1.val (Lbl.ent l) = some ⟨Q⟩ → g.2.1.val (Lbl.ent l) = some ⟨Q'⟩ → Q = Q')
    (hc : ∀ c c', p.2.2.1.val (Lbl.ent l) = some c → g.2.2.1.val (Lbl.ent l) = some c' → c.fml = c'.fml) :
    TAct sem T p l T' p' := by
  cases h₀ with
  | fork => simp [Lbl.made] at hmade
  | newlock => simp [Lbl.made] at hmade
  | stop => exact hpl.elim
  | join a Q pq hj ha hj' =>
    cases h with
    | join _ Q' _ hjg hag _ =>
      obtain rfl := hh Q Q' (hdl_sub (Sub.of_join_right hj)) (hdl_sub (Sub.of_join_right hjg))
      exact .join a Q pq hj hag hj'
  | detach a Q e hj hQ ha he =>
    cases h with
    | detach _ Q' e' hjg _ hag he' =>
      obtain rfl := hh Q Q' (hdl_sub (Sub.of_join_right hj)) (hdl_sub (Sub.of_join_right hjg))
      exact .detach a Q e' hj hQ hag he'
  | acquire ℓ cl r hh' hj hl hj₁ hj' =>
    cases h with
    | acquire _ cl' _ _ hjg hlg _ _ =>
      obtain ⟨c₁, hc₁, hf₁⟩ := cell_fml_of_cell hj
      obtain ⟨c₂, hc₂, hf₂⟩ := cell_fml_of_cell hjg
      have e : cl.fml = cl'.fml := hf₁.symm.trans ((hc c₁ c₂ hc₁ hc₂).trans hf₂)
      rw [← e] at hlg ⊢
      exact .acquire ℓ cl r hh' hj hlg hj₁ hj'
  | release ℓ cl pR hh' hj hl hpR hj₀ hj' =>
    cases h with
    | release _ cl' _ _ hjg hlg _ _ _ =>
      obtain ⟨c₁, hc₁, hf₁⟩ := cell_fml_of_cell hj
      obtain ⟨c₂, hc₂, hf₂⟩ := cell_fml_of_cell hjg
      have e : cl.fml = cl'.fml := hf₁.symm.trans ((hc c₁ c₂ hc₁ hc₂).trans hf₂)
      rw [← e] at hlg ⊢
      exact .release ℓ cl pR hh' hj hlg hpR hj₀ hj'
  | destroy ℓ R r hj hl hj' =>
    cases h with
    | destroy _ R' _ hjg hlg _ =>
      obtain ⟨c₁, hc₁, hf₁⟩ := cell_fml_of_cell hj
      obtain ⟨c₂, hc₂, hf₂⟩ := cell_fml_of_cell hjg
      have e : R = R' := hf₁.symm.trans ((hc c₁ c₂ hc₁ hc₂).trans hf₂)
      subst e
      exact .destroy ℓ R r hj hlg hj'

private theorem _root_.SSA.Pool.TAct.gv_disj' {T T' Ta Ta' : Tbl 𝔸 W Fml} {p p' q q' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {Pc Po : Finset 𝔸} (h : TAct sem T p l T' p') (ha : TAct sem Ta q l Ta' q')
    (hmade : l.made = ∅) (hpl : l.plain)
    (hlkC : ∀ R e, T.lk.val (Lbl.ent l) = some (R, e) → Disjoint (tkn e.part) (Pc ∪ Po))
    (hthC : ∀ R e, T.th.val (Lbl.ent l) = some (R, e) → Disjoint (tkn e.part) (Pc ∪ Po))
    (hq : Disjoint (tkn q) (Pc ∪ Po)) : Disjoint (tkn (Lbl.gv l)) (Po ∪ Pc) := by
  rw [Finset.union_comm]
  cases h with
  | fork => simp [Lbl.made] at hmade
  | newlock => simp [Lbl.made] at hmade
  | stop => exact hpl.elim
  | join a R pq hj hr =>
    simp only [Lbl.ent, Lbl.gv] at hthC ⊢
    exact hthC R (.stopped pq) hr
  | detach =>
    show Disjoint (tkn (emp : Part 𝔸 W Fml)) _
    rw [part_emp]
    simp [tkn]
  | acquire ℓ cl r hh hj hl =>
    simp only [Lbl.ent, Lbl.gv] at hlkC ⊢
    exact hlkC _ (.free r) hl
  | destroy ℓ R r hj hl =>
    simp only [Lbl.ent, Lbl.gv] at hlkC ⊢
    exact hlkC _ (.free r) hl
  | release ℓ cl pR hh hj hl hpR hj₀ =>
    cases ha with
    | release _ _ _ _ hja _ _ hj₀a =>
      simp only [Lbl.gv]
      exact Finset.disjoint_of_subset_left ((tkn_subset_of_join hj₀a).trans
        (tkn_subset_of_join hja)) hq

private theorem back_ent_lk' {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {gL gE p p' qa qb : Part 𝔸 W Fml} {pre : List (𝔸 × 𝔸)} {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) (hact : TAct sem σ.toTbl p l T' p')
    (hlk : (Lbl.isLk l) = true) (hmade : l.made = ∅) (hab : Join qa qb x.prod) (hpk : Sub x.park qb)
    (hpa : ∀ c, p.2.2.1.val (Lbl.ent l) = some c → c.held = true →
      ∃ c', qa.2.2.1.val (Lbl.ent l) = some c' ∧ c'.held = true) :
    ((bdPerm pre • x.pool).lk.val (Lbl.ent l) = none ∨
      ∃ e, (bdPerm pre • x.pool).lk.val (Lbl.ent l) = some e ∧ e.2.isHeld = true) ∧
      (Lbl.ent l) ∉ x.park.2.2.1.dom := by
  have hfx := (hI.fix_own hP).1
  have hpriv : (Lbl.ent l) ∉ x.priv := fun h => Finset.disjoint_left.1 hI.privApart h
    (hact.ent_mem hmade)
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
    simp only [Lbl.ent] at hpriv hpa ⊢
    obtain ⟨cp, hcp, hcph⟩ := held_sub (Sub.of_join_right hj)
      (show (cell W ℓ cl).2.2.1.val ℓ = some cl from FMap.val_single_self ℓ _) hh
    obtain ⟨ca, hca, hcah⟩ := hpa cp hcp hcph
    refine ⟨?_, fun hm => ?_⟩
    · rw [hfx]
      cases hx : x.pool.lk.val ℓ with
      | none => exact Or.inl rfl
      | some e =>
        obtain ⟨R', e'⟩ := e
        cases e' with
        | free r' =>
          exfalso
          obtain ⟨cl', hcl', hcl'f⟩ := hI.cpFree _ R' r' hx hpriv
          obtain ⟨cz, hcz, hczh⟩ := held_sub (Sub.of_join_left hab) hca hcah
          rw [hcl'] at hcz
          obtain rfl := Option.some.inj hcz
          rw [hcl'f] at hczh
          cases hczh
        | held => exact Or.inr ⟨_, rfl, rfl⟩
    · obtain ⟨R', hR'⟩ := hI.parkLk _ hm
      obtain ⟨c', hc', hc'h⟩ := held_sub hpk hR' rfl
      have h1 := cells_at hab ℓ
      rw [hca, hc'] at h1
      exact held_clash h1 hcah hc'h

private theorem back_ent_th' {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {gL gE p p' qa qb : Part 𝔸 W Fml} {pre : List (𝔸 × 𝔸)} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {σ' : Cfg 𝔸 S W Fml Y} {g' z' : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) (hact : TAct sem σ.toTbl p l T' p')
    (hlk : (Lbl.isLk l) = false) (hmade : l.made = ∅) (hpl : l.plain) (hnin : (Lbl.ent l) ∉ gh.Pc)
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ') (hF' : FitsAt sem σ' g' z')
    (hz'h : ∀ R : Fml, p.2.1.val (Lbl.ent l) = some ⟨R⟩ → z'.2.1.val (Lbl.ent l) = some ⟨R⟩)
    (hab : Join qa qb x.prod) (hpk : Sub x.park qb)
    (hpa : ∀ e, p.2.1.val (Lbl.ent l) = some e → ∃ e', qa.2.1.val (Lbl.ent l) = some e') :
    (σ'.th.val (Lbl.ent l) = σ.th.val (Lbl.ent l) ∨ ((∃ a, l = .detach a) ∧ ∃ R e e₂,
      σ.th.val (Lbl.ent l) = some (R, e) ∧ σ'.th.val (Lbl.ent l) = some (R, e₂) ∧ e₂.part = emp)) ∧
      ((Lbl.ent l) ∈ x.pool.th.dom → ((x.pool.th.val (Lbl.ent l)).map fun e => e.2.part).getD emp = emp) := by
  have hfx := (hI.fix_own hP).2
  have hpriv : (Lbl.ent l) ∉ x.priv := fun h => Finset.disjoint_left.1 hI.privApart h
    (hact.ent_mem hmade)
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
    simp only [Lbl.ent] at hpriv hnin hz'h hpa ⊢
    have hpa' : p.2.1.val a = some ⟨R⟩ := hdl_sub (Sub.of_join_right hj)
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
        rw [hσ', hz'h R hpa'] at h1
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
        obtain ⟨e', he'⟩ := hdl_sub' hpk hhv
        obtain ⟨e'', he''⟩ := hpa _ hpa'
        have h1 := FMap.join_iff.1 (part_join_iff.1 hab).2.1 a
        rw [he'', he'] at h1
        exact hdl_clash h1

private theorem back_env_out_node (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {σ₂ : Cfg 𝔸 S W Fml Y} {g₂ g₂' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {B V P : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml} {l' : SSA.Pool.Lbl 𝔸 W Fml}
    {T₀ T₀' : Tbl 𝔸 W Fml}
    (hl : LRel NoRes l (.node l' : MvLbl 𝔸 W Fml Y)) (hy : y.env = ⟨σ₂, g₂, q, V, P⟩)
    (_hnew : Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (.node l' : MvLbl 𝔸 W Fml Y)
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (_hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (B \ V) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (B ∩ V) s₀)
    (hg₂' : BigJoin ((σ₂.setThr s c' p').part (E.part q)) (σ₂.setThr s c' p').slots g₂')
    (hs : σ₂.pool.val s = some (c, p)) (hn : NodeOf c l' B N c') (hact : TAct sem T₀ p l' T₀' p')
    (hmade : l'.made = ∅) (hx : x₁.env = ⟨σ₂.setThr s c' p', g₂', q, V \ B, P⟩)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown)
    (_hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
      Disjoint y.env.pool.pool.dom y.env.pool.out.dom) :
    BackRestAt M sem E fz own G bs gh D σ g z y (B \ V) N l false σ₁ g₁ x₁ := by
  have hσ₂ : σ₂ = y.env.pool := by rw [hy]
  have hg₂e : g₂ = y.env.prod := by rw [hy]
  have hVe : V = y.env.free := by rw [hy]
  have hPe : P = y.env.priv := by rw [hy]
  have hqe : q = y.env.env := by rw [hy]
  subst hσ₂ hg₂e hVe hPe hqe
  have hsm := FMap.mem_dom_of_eq_some hs
  intro D' σ' x' hT hI hDσ hDy hfit hlw hlw' hmv hF₁ hd hout hout₁ hPr hgs hgs₁ hNs hHeap₁ hI₁
  cases hl
  obtain ⟨hpl, -, hpv, hbd, hsn, hpk⟩ := hkeep
  have hBs : B \ y.env.free ⊆ x₁.seen := by
    rw [hsn]; intro m hm; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
  obtain ⟨pre, hbsq, hP, hPool, hTbl, hLib, -, -, zT, hFT⟩ := id hT
  have hpl' : l'.plain := hn.plain
  cases hmv with
  | node hea hnw =>
  rename_i T'
  have hS := EAct.tact_of_plain hea hpl'
  set n := (Lbl.ent l') with hndef
  -- the name of the entry
  have hnT : n ∈ σ.lk.dom ∪ σ.th.dom := hS.ent_mem hmade
  have hpriv : n ∉ y.priv := fun h => Finset.disjoint_left.1 hI.privApart h hnT
  have hnop : n ∉ y.env.priv := fun h => Finset.disjoint_left.1 hI.libPrivApart h hnT
  -- the part of the old thread, in the product of the lazy side
  set gL := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env with hgL
  obtain ⟨Rp, -, hpRp⟩ := Cfg.take_thr hI.libProd hs
  obtain ⟨Ry, hRyB, hRy⟩ := Cfg.take_env hI.prodOk
  have hpS : Sub (stripTok y.env.priv p) gL := Sub.of_join_left (stripTok_join hpRp)
  have hpkR : Sub y.park Ry := by
    obtain ⟨r₀, hr₀⟩ := hI.parkRest
    obtain ⟨R', -, hR'⟩ := hRyB.take (Finset.mem_erase.2 ⟨by simp, Cfg.rest_mem_slots⟩)
    exact Sub.trans ⟨r₀, hr₀⟩ ⟨R', join_comm hR'⟩
  have hhdlS : (stripTok y.env.priv p).2.1.val n = p.2.1.val n := by
    show (if n ∈ y.env.priv then none else p.2.1.val n) = _
    rw [ite_eq_right hnop]
  have hcellS : (stripTok y.env.priv p).2.2.1.val n = p.2.2.1.val n := by
    show (if n ∈ y.env.priv then none else p.2.2.1.val n) = _
    rw [ite_eq_right hnop]
  have hnyp : n ∈ tkn y.prod :=
    tkn_subset_of_join hRy (tkn_subset_of_join (stripTok_join hpRp)
      (mem_tkn_stripTok (hact.ent_tkn hmade hpl') hnop))
  have hnPc : n ∉ gh.Pc := fun h => Finset.disjoint_left.1 hI.tsEnv hnyp (Finset.mem_union_left _ h)
  have hgLd : Disjoint (tkn gL) (gh.Pc ∪ y.env.priv) :=
    Finset.disjoint_of_subset_left (tkn_subset_of_join hRy) hI.tsEnv
  -- the node of the old thread on the table of the pool of the source
  have hgsh : g.2.1.val n = y.prod.2.1.val n := by
    rw [show g.2.1 = y.shown.2.1 from congrArg (fun r => r.1) hgs]
    exact LzSt.shown_hdl y hpriv
  have hactσ : TAct sem σ.toTbl p l' T' p' := by
    refine TAct.src hact hS hmade hpl' (fun Q Q' hQ hQ' => ?_) (fun c₀ c₀' hc hc' => ?_)
    · have h1 := hdl_sub_eq (Sub.trans hpS (Sub.of_join_left hRy)) (hhdlS.trans hQ)
      rw [hgsh, h1] at hQ'
      exact Excl.mk.inj (Option.some.inj hQ')
    · obtain ⟨c₁, hc₁, hf₁⟩ := cell_fml_of_sub (Sub.trans hpS (Sub.of_join_left hRy))
        (hcellS.trans hc)
      have hg3 : g.2.2.1 = y.shown.2.2.1 := congrArg (fun r => r.2.1) hgs
      rw [hg3] at hc'
      by_cases hnl : n ∈ y.pool.lk.dom
      · rw [LzSt.shown_cell y hnl hpriv, hc₁] at hc'
        rw [← Option.some.inj hc', ← hf₁]
        rfl
      · rw [LzSt.shown_cell_out y hnl hpriv, hc₁] at hc'
        rw [← Option.some.inj hc', ← hf₁]
  -- the part of the label
  obtain ⟨Ta, Ta', hEa⟩ := hok
  have hgv : Disjoint (tkn (Lbl.gv l')) x'.priv := by
    rw [hLib.priv]
    exact hactσ.gv_disj' (EAct.tact_of_plain hEa hpl') hmade hpl'
      (fun R e h => (hI.tsLkOut n hnPc R e h).1) (fun R e h => hI.tsThOut n hnPc R e h) hgLd
  have hnP : n ∉ x'.priv := by
    rw [hLib.priv, Finset.mem_union, not_or]; exact ⟨hnop, hnPc⟩
  -- the thread in the target, and the product of the other slots
  have hσs : σ.pool.val s = none := FMap.val_eq_none (Finset.disjoint_left.1 hI.libThr hsm)
  have ht₂ : x'.pool.pool.val s = some (c, p) := by rw [hLib.pool, hs]; rfl
  have htm₂ : s ∈ x'.pool.pool.dom := FMap.mem_dom_of_eq_some ht₂
  obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hLib.prod ht₂
  set Px := x'.priv with hPxdef
  have hgS : Join (stripTok Px p) (stripTok Px R) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') :=
    stripTok_join hpR
  have hSA := hactσ.strip hnP hgv
  -- the entry of the target at `n`
  have hz'h : ∀ Rf : Fml, p.2.1.val n = some ⟨Rf⟩ → zT.2.1.val n = some ⟨Rf⟩ := by
    intro Rf hRf
    have h1 : (stripTok Px p).2.1.val n = some ⟨Rf⟩ := by
      show (if n ∈ Px then none else p.2.1.val n) = _
      rw [ite_eq_right hnP, hRf]
    obtain ⟨Rest, -, hRest⟩ := Cfg.take_env hFT.prod
    exact hdl_sub (Sub.trans (Sub.of_join_right (join_hdl_erase h1))
      (Sub.trans (Sub.of_join_left hgS) (Sub.of_join_left hRest)))
  have hpaL : ∀ cc, p.2.2.1.val n = some cc → cc.held = true →
      ∃ c'', gL.2.2.1.val n = some c'' ∧ c''.held = true := fun cc hcc hh =>
    held_sub hpS (hcellS.trans hcc) hh
  have hpaH : ∀ e, p.2.1.val n = some e → ∃ e', gL.2.1.val n = some e' := fun e he =>
    hdl_sub' hpS (hhdlS.trans he)
  have hlk2 : (Lbl.isLk l') = true → σ'.toTbl.lk.val n = σ.toTbl.lk.val n := by
    intro hlk
    obtain ⟨hown, hpark⟩ := back_ent_lk' hI hP hactσ hlk hmade hRy hpkR hpaL
    rw [← hndef] at hown hpark
    show σ'.lk.val n = σ.lk.val n
    rw [hTbl.lk n]
    rcases hown with h | ⟨e, h, hh⟩
    · rw [h]; simp [hnPc, hpark]
    · rw [h]; simp only [hh]; exact ite_eq_right fun h' => by simp at h'; exact hpriv h'
  have hth2 := fun hlk =>
    back_ent_th' hI hP hactσ hlk hmade hpl' hnPc hTbl hFT hz'h hRy hpkR hpaH
  obtain ⟨T₂', hTA2, hT2lk, hT2th⟩ := hSA.retable (T₂ := σ'.toTbl) hlk2 (fun hlk => (hth2 hlk).1)
  -- the move of the target
  obtain ⟨gS₁, z'', hgS₁, hF''⟩ := TAct.fit_frame c hFT hgS hTA2 hpl'
  have hTAg := hTA2.frame hgS hgS₁
  obtain ⟨g₁', hg₁', hsg₁⟩ := unstrip_join (X := x'.prod) hgS₁ fun m hm => by
    have hte := hactσ.tokEq (m := m) (fun e => hnP (by rw [hndef, ← e]; exact hm))
      (fun h => Finset.disjoint_left.1 hgv h hm)
    rw [hte.1, hte.2.1, hte.2.2]
    exact ⟨hpR.2.1 m, hpR.2.2.1 m, hpR.2.2.2 m⟩
  have hgE : E.part x'.env = E.part y.env.env := congrArg E.part hLib.env
  have hsl₂ : (x'.pool.setThr s c' p').slots = x'.pool.slots := by
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 htm₂)]
  have hgX : BigJoin ((x'.pool.setThr s c' p').part (E.part x'.env))
      (x'.pool.setThr s c' p').slots g₁' := by
    rw [hgE, Cfg.part_setThr, hsl₂]
    exact BigJoin.replace (Cfg.thr_mem_slots.2 htm₂) hR hg₁'
  have hbsT : BStep M sem x'.pool s B N (.node l') (x'.pool.setThr s c' p') :=
    BStep.node ht₂ hn hact
  have hMv : Move sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (.node l') (σ'.withTbl T₂')
      (stripTok x'.priv g₁') := by
    rw [hsg₁]
    exact Move.node (EAct.node hpl' hTAg) (by rw [hn.new_eq]; exact Finset.disjoint_empty_left _)
  have hF''' : FitsAt sem (σ'.withTbl T₂') (stripTok x'.priv g₁') z'' := by
    rw [hsg₁]; exact hF''
  have hTe := hactσ.tbl_eq
  have hM : Mrg fz (y.env.pool.setThr s c' p') (σ.withTbl T') gh.Pc (x'.pool.setThr s c' p') := by
    refine ⟨orElse_insert_fst hLib.pool s (c', p'), hLib.tok, hLib.out, hLib.rest, fun ℓ => ?_,
      fun a => ?_⟩
    · show x'.pool.lk.val ℓ = if ℓ ∈ gh.Pc then T'.lk.val ℓ else y.env.pool.lk.val ℓ
      rw [hLib.lk ℓ]
      by_cases hℓ : ℓ ∈ gh.Pc
      · rw [ite_eq_left hℓ, ite_eq_left hℓ]
        exact ((hS.val_ne (m := ℓ) (fun e => hnPc (by rw [hndef, ← e]; exact hℓ))).1).symm
      · rw [ite_eq_right hℓ, ite_eq_right hℓ]
    · show x'.pool.th.val a = if a ∈ gh.Pc then T'.th.val a else y.env.pool.th.val a
      rw [hLib.th a]
      by_cases ha : a ∈ gh.Pc
      · rw [ite_eq_left ha, ite_eq_left ha]
        exact ((hS.val_ne (m := a) (fun e => hnPc (by rw [hndef, ← e]; exact ha))).2).symm
      · rw [ite_eq_right ha, ite_eq_right ha]
  have hPT : ∀ pre₀ : List (𝔸 × 𝔸), bs = pre₀ ++ y.bound →
      BackPool (bdPerm pre₀) σ y σ' → BackTbl (bdPerm pre₀) gh.Pc σ y σ' →
      BackPool (bdPerm pre₀) (σ.withTbl T') y (σ'.withTbl T₂') ∧
      BackTbl (bdPerm pre₀) gh.Pc (σ.withTbl T') y (σ'.withTbl T₂') := by
    intro pre₀ hb₀ hPo hTb
    obtain rfl : pre₀ = pre := List.append_cancel_right (hb₀.symm.trans hbsq)
    refine ⟨?_, ?_⟩
    · -- the pool of the target
      refine ⟨hPo.pool, hPo.tok, hPo.out, ?_⟩
      obtain ⟨r₀, ph, h1, h2, h3⟩ := hPo.rest
      refine ⟨r₀, ph, h1, ?_, h3⟩
      have hdm : ∀ a, a ≠ n → (a ∈ (σ.withTbl T').th.dom ↔ a ∈ σ.th.dom) :=
        fun a ha => by
          have e : (σ.withTbl T').th.val a = σ.th.val a := hTe.2 a fun h => ha h.1
          rw [FMap.mem_dom_iff, FMap.mem_dom_iff, e]
      by_cases hlk : (Lbl.isLk l') = true
      · convert h2 using 1
        refine Finset.filter_congr fun a _ => ?_
        have e : (σ.withTbl T').th.val a = σ.th.val a :=
          hTe.2 a fun h => by rw [hlk] at h; exact absurd h.2 (by simp)
        rw [FMap.mem_dom_iff, FMap.mem_dom_iff, e]
      · have hlk' : (Lbl.isLk l') = false := by simpa using hlk
        have h0 : T'.th.val n = none := hactσ.th_ent_none hlk' hmade hpl'
        have hn0 : n ∉ (σ.withTbl T').th.dom := FMap.not_mem_dom_iff.2 h0
        have hnσ : n ∈ σ.th.dom := hactσ.th_ent_mem hlk' hmade hpl'
        by_cases hnd : n ∈ y.pool.th.dom
        · have h2' := BigJoin.insert (fun h => (Finset.mem_filter.1 h).2.2 hnσ) h2
            (show Join ((y.pool.th.val n).map (fun e => e.2.part) |>.getD emp) ph ph by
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
        by_cases hc : ℓ = n ∧ (Lbl.isLk l') = true
        · rw [ite_eq_left hc, hc.1]
          obtain ⟨hown, hpark⟩ := back_ent_lk' hI hP hactσ hc.2 hmade hRy hpkR hpaL
          rw [← hndef] at hown hpark
          rcases hown with h | ⟨e, h, hh⟩
          · rw [h]; simp [hnPc, hpark]; rfl
          · rw [h]; simp only [hh]
            rw [ite_eq_right fun h' => by simp at h'; exact hpriv h']
            rfl
        · rw [ite_eq_right hc]
          have e : (σ.withTbl T').lk.val ℓ = σ.lk.val ℓ :=
            hTe.1 ℓ fun h => hc ⟨h.1, h.2⟩
          rw [e]
          exact hTb.lk ℓ
      · show T₂'.th.val a = _
        rw [hT2th a]
        by_cases hc : a = n ∧ (Lbl.isLk l') = false
        · rw [ite_eq_left hc, hc.1]
          have h0 : T'.th.val n = none := hactσ.th_ent_none hc.2 hmade hpl'
          have hn0 : n ∉ (σ.withTbl T').th.dom := FMap.not_mem_dom_iff.2 h0
          rw [h0]
          split_ifs with hA hB hD
          · exact absurd hB fun h => h.elim hpriv hn0
          · rfl
          · rfl
          · exact h0.symm
        · rw [ite_eq_right hc]
          have e1 : (σ.withTbl T').th.val a = σ.th.val a :=
            hTe.2 a fun h => hc ⟨h.1, h.2⟩
          have e2 : a ∈ (σ.withTbl T').th.dom ↔ a ∈ σ.th.dom := by
            rw [FMap.mem_dom_iff, FMap.mem_dom_iff, e1]
          rw [hTb.th a]
          simp only [e1, e2]
  obtain ⟨D'', σ'', x'', hrel, hreach⟩ := env_out_core H hT hDy hzD hfit hout hI hd hx hpl hpv hpk
    hbd hBs hNs hPr hI₁ hbsT hmade hgX hMv hF''' hPT hM hnb
  exact ⟨D'', σ'', x'', hrel, fun _ => hreach, fun h => absurd h (by simp)⟩

theorem proof_back_env_thr_out (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {g₂ g₂' : Part 𝔸 W Fml} {q : E.Q}
    {s : 𝔸} {B V P : Finset 𝔸}
    (hl : LRel NoRes l l₀) (hy : y.env = ⟨σ₂, g₂, q, V, P⟩)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (B \ V) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (B ∩ V) s₀)
    (hg₂' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₂')
    (hbs : BStep M sem σ₂ s B N l₀ σ₂') (hmade : l₀.made = ∅)
    (hx : x₁.env = ⟨σ₂', g₂', q, V \ B, P⟩)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok y.priv p = p)
    (hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
      Disjoint y.env.pool.pool.dom y.env.pool.out.dom) :
    BackRestAt M sem E fz own G bs gh D σ g z y (B \ V) N l false σ₁ g₁ x₁ := by
  cases hbs with
  | base hs hnf hj hact hj' hdv hsN =>
    exact back_env_out_base H hl hy hprod hkeep hnb hg₂' hs hnf hj hact hj' hdv hsN hx hzD hg
  | fork hs => exact (Finset.singleton_ne_empty _ hmade).elim
  | stop hs htk hp =>
    exact back_env_out_stop H hl hy hprod hkeep hnb hs htk hp hg₂' hx hzD hg hstp
  | stopRest hs htk hp hr =>
    exact back_env_out_stopRest H hl hy hprod hkeep hnb hs htk hp hr hg₂' hx hzD hg
  | ret hs =>
    exact proof_back_env_thr_own H hl hy hnew hok hprod hkeep hnb hg₂' (Step.ret hs) rfl
      (fun k v κ p h => by
        rw [hs] at h
        exact Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj h))) (by rw [hx]; simp) hzD hg hold
  | node hs hn hact =>
    exact back_env_out_node H hl hy (hnew _ rfl) hok hprod hkeep hnb hg₂' hs hn hact hmade hx hzD hg hold

theorem proof_back_env_thr (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hlb : LbThr M sem E y.env B N l₀ x₁.env)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hzD : supp z.1 ⊆ D) (hgv : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok y.priv p = p)
    (hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
      Disjoint y.env.pool.pool.dom y.env.pool.out.dom) :
    BackRestAt M sem E fz own G bs gh D σ g z y B N l false σ₁ g₁
      x₁ := by
  generalize hye : y.env = o at hlb
  generalize hxe : x₁.env = o₁ at hlb
  cases hlb with
  | out hbs hmade hnb hg =>
    exact proof_back_env_thr_out H hl hye hnew hok hprod hkeep hnb hg hbs hmade hxe hzD hgv hstp hold
  | own hst hna hnb hg =>
    exact proof_back_env_thr_own H hl hye hnew hok hprod hkeep hnb hg hst rfl hna hxe hzD hgv hold

end

end SSA.V292a0645.SC.Pool
