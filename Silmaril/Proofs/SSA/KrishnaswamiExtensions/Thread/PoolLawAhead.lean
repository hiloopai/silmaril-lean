module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawAhead.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {a b : 𝔸}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_thDel_comm (a b : 𝔸) : (T.thDel a).thDel b = (T.thDel b).thDel a := by
  show (⟨T.lk, (T.th.erase a).erase b⟩ : Tbl 𝔸 W Fml) = ⟨T.lk, (T.th.erase b).erase a⟩
  congr 1
  refine FMap.ext_val (funext fun k => ?_)
  simp only [FMap.val_erase]
  split_ifs <;> rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_thDel_thIns_self (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    (T.thIns a e).thDel a = T.thDel a := by
  show (⟨T.lk, (T.th.insert a e).erase a⟩ : Tbl 𝔸 W Fml) = ⟨T.lk, T.th.erase a⟩
  rw [fmap_erase_insert_self]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_thIns_self {e : Fml × ThrE (Part 𝔸 W Fml)} (h : T.th.val a = some e) : T.thIns a e = T := by
  show (⟨T.lk, T.th.insert a e⟩ : Tbl 𝔸 W Fml) = T
  rw [fmap_insert_eq_self h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_thIns_thDel (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    (T.thDel a).thIns a e = T.thIns a e := by
  show (⟨T.lk, (T.th.erase a).insert a e⟩ : Tbl 𝔸 W Fml) = ⟨T.lk, T.th.insert a e⟩
  congr 1
  refine FMap.ext_val (funext fun k => ?_)
  by_cases hk : k = a
  · subst hk
    rw [FMap.val_insert_self, FMap.val_insert_self]
  · rw [FMap.val_insert_of_ne _ hk, FMap.val_insert_of_ne _ hk, FMap.val_erase_of_ne _ hk]

end Tbl

theorem proof_no_two_hdl {a : 𝔸} {Q Q' : Fml} {p₀ g y : Part 𝔸 W Fml} (h : Join p₀ (hdl W a Q') g)
    (hy : Join (hdl W a Q) g y) : False := by
  have hg : g.2.1.val a = some ⟨Q'⟩ := hdl_sub ⟨p₀, h⟩
  have h1 := hy.2.1 a
  rw [show (hdl W a Q).2.1.val a = some ⟨Q⟩ from FMap.val_single_self a _, hg] at h1
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact Excl.not_cjoin hc

theorem proof_mem_supp_of_hdl {a : 𝔸} {Q : Fml} {p₀ p : Part 𝔸 W Fml} (h : Join p₀ (hdl W a Q) p) :
    a ∈ supp (𝔸 := 𝔸) p := by
  have h1 : a ∈ p.2.1.dom := FMap.mem_dom_of_eq_some (hdl_sub ⟨p₀, h⟩)
  have h2 : supp (𝔸 := 𝔸) p.2.1 ⊆ supp (𝔸 := 𝔸) p := by
    rw [show p = (p.1, p.2.1, p.2.2) from rfl, supp_prod, supp_prod]
    exact Finset.subset_union_left.trans Finset.subset_union_right
  exact h2 (FMap.dom_subset_supp _ h1)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem RunOk.proof_of_eq {T T₁ : Tbl 𝔸 W Fml} {a : 𝔸} {z z' : Part 𝔸 W Fml} (h : RunOk T a z)
    (e : T₁.th.val a = T.th.val a) (e' : z'.2.2.2.val a = z.2.2.2.val a) : RunOk T₁ a z' :=
  ⟨fun Q hQ => e'.trans (h.1 Q (e.symm.trans hQ)),
    fun Q x hx => e'.trans (h.2 Q x (e.symm.trans hx))⟩

theorem TAct.proof_thDel_down {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (hact : TAct sem (T.thDel a) g l T' g') (hm : a ∉ l.made) :
    ∃ T₁, TAct sem T g l T₁ g' ∧ T₁.thDel a = T' ∧ T₁.th.val a = T.th.val a := by
  have hna : ∀ {b : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)}, (T.thDel a).th.val b = some e →
      b ≠ a := by
    rintro b e hb rfl
    rw [show (T.thDel b).th.val b = none from FMap.val_erase_self _ _] at hb
    cases hb
  have hv : ∀ {b : 𝔸}, b ≠ a → (T.thDel a).th.val b = T.th.val b := fun hne =>
    FMap.val_erase_of_ne _ hne
  cases hact with
  | fork b Q' hb hj =>
    have hne : b ≠ a := fun e => hm (Finset.mem_singleton.2 e.symm)
    exact ⟨_, .fork b Q' ((hv hne).symm.trans hb) hj, Tbl.thDel_thIns_comm hne _,
      FMap.val_insert_of_ne _ hne.symm _⟩
  | stop b Q' pq' hb hpq' hj =>
    have hne := hna hb
    exact ⟨_, .stop b Q' pq' ((hv hne).symm.trans hb) hpq' hj, Tbl.thDel_thIns_comm hne _,
      FMap.val_insert_of_ne _ hne.symm _⟩
  | join b Q' pq' hj hb hj' =>
    have hne := hna hb
    exact ⟨_, .join b Q' pq' hj ((hv hne).symm.trans hb) hj', Tbl.proof_thDel_comm b a,
      FMap.val_erase_of_ne _ hne.symm⟩
  | detach b Q' e hj hQ' hb he =>
    have hne := hna hb
    exact ⟨_, .detach b Q' e hj hQ' ((hv hne).symm.trans hb) he, Tbl.proof_thDel_comm b a,
      FMap.val_erase_of_ne _ hne.symm⟩
  | newlock ℓ R pR hP hl hpR hj hj' => exact ⟨_, .newlock ℓ R pR hP hl hpR hj hj', rfl, rfl⟩
  | acquire ℓ cl r hh hj hl hj₁ hj' => exact ⟨_, .acquire ℓ cl r hh hj hl hj₁ hj', rfl, rfl⟩
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    exact ⟨_, .release ℓ cl pR hh hj hl hpR hj₀ hj', rfl, rfl⟩
  | destroy ℓ R r hj hl hj' => exact ⟨_, .destroy ℓ R r hj hl hj', rfl, rfl⟩

namespace Behind

variable {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml} {T T₁ : Tbl 𝔸 W Fml}

theorem proof_entry (h : Behind sem a Q pq T) : ∃ e, T.th.val a = some (Q, e) ∧ e.part = pq := by
  cases h with
  | stopped _ ha => exact ⟨_, ha, rfl⟩
  | running hpq _ ha => exact ⟨_, ha, hpq.symm⟩

theorem proof_of_eq (h : Behind sem a Q pq T) (e : T₁.th.val a = T.th.val a) :
    Behind sem a Q pq T₁ := by
  cases h with
  | stopped hpq ha => exact .stopped hpq (e.trans ha)
  | running hpq hQ ha => exact .running hpq hQ (e.trans ha)

theorem proof_tact (h : Behind sem a Q pq T) {p₀ p p' : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Q) p)
    (hj' : Join p₀ pq p') : ∃ l : Lbl 𝔸 W Fml, l.plain ∧ TAct sem T p l (T.thDel a) p' := by
  cases h with
  | stopped _ ha => exact ⟨.join a pq, trivial, .join a Q pq hj ha hj'⟩
  | running hpq hQ ha =>
    subst hpq
    obtain rfl : p' = p₀ := join_func hj' (join_emp p₀)
    exact ⟨.detach a, trivial, .detach a Q .running hj hQ ha rfl⟩

theorem proof_act_up (h : Behind sem a Q pq T) {g g' y : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (hact : TAct sem T g l T₁ g') (hy : Join (hdl W a Q) g y) (hns : ∀ pq', l ≠ .stop a pq') :
    TAct sem (T.thDel a) g l (T₁.thDel a) g' ∧ T₁.th.val a = T.th.val a := by
  obtain ⟨e₀, he₀, -⟩ := h.proof_entry
  have hv : ∀ {b : 𝔸}, b ≠ a → (T.thDel a).th.val b = T.th.val b := fun hne =>
    FMap.val_erase_of_ne _ hne
  cases hact with
  | fork b Q' hb hj =>
    have hne : b ≠ a := by
      rintro rfl
      rw [he₀] at hb
      cases hb
    rw [Tbl.thDel_thIns_comm hne]
    exact ⟨.fork b Q' ((hv hne).trans hb) hj, FMap.val_insert_of_ne _ hne.symm _⟩
  | stop b Q' pq' hb hpq' hj =>
    have hne : b ≠ a := fun e => hns pq' (by rw [e])
    rw [Tbl.thDel_thIns_comm hne]
    exact ⟨.stop b Q' pq' ((hv hne).trans hb) hpq' hj, FMap.val_insert_of_ne _ hne.symm _⟩
  | join b Q' pq' hj hb hj' =>
    have hne : b ≠ a := by
      rintro rfl
      exact proof_no_two_hdl hj hy
    rw [Tbl.proof_thDel_comm b a]
    exact ⟨.join b Q' pq' hj ((hv hne).trans hb) hj', FMap.val_erase_of_ne _ hne.symm⟩
  | detach b Q' e hj hQ' hb he =>
    have hne : b ≠ a := by
      rintro rfl
      exact proof_no_two_hdl hj hy
    rw [Tbl.proof_thDel_comm b a]
    exact ⟨.detach b Q' e hj hQ' ((hv hne).trans hb) he, FMap.val_erase_of_ne _ hne.symm⟩
  | newlock ℓ R pR hP hl hpR hj hj' => exact ⟨.newlock ℓ R pR hP hl hpR hj hj', rfl⟩
  | acquire ℓ cl r hh hj hl hj₁ hj' => exact ⟨.acquire ℓ cl r hh hj hl hj₁ hj', rfl⟩
  | release ℓ cl pR hh hj hl hpR hj₀ hj' => exact ⟨.release ℓ cl pR hh hj hl hpR hj₀ hj', rfl⟩
  | destroy ℓ R r hj hl hj' => exact ⟨.destroy ℓ R r hj hl hj', rfl⟩

theorem proof_eact_down (h : Behind sem a Q pq T) {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} (hact : EAct sem (T.thDel a) g l T' g') (hm : a ∉ l.made)
    (hrun : ∀ Q', g.2.2.2.val a = some ⟨Q'⟩ → T.th.val a = some (Q', .running)) :
    ∃ T₁, EAct sem T g l T₁ g' ∧ Behind sem a Q pq T₁ ∧ T₁.thDel a = T' ∧
      (∀ x, T.th.val a = some (Q, .stopped x) → T₁.th.val a = some (Q, .stopped x)) ∧
      ∀ z : Part 𝔸 W Fml, RunOk T a z → RunOk T₁ a (l.adj z) := by
  cases hact with
  | fork b Q' ha' hj =>
    have hne : b ≠ a := fun e => hm (Finset.mem_singleton.2 e.symm)
    obtain ⟨T₁, h1, h2, h3⟩ := ha'.proof_thDel_down hm
    exact ⟨T₁, .fork b Q' h1 hj, h.proof_of_eq h3, h2, fun x hx => h3.trans hx,
      fun z hz => hz.proof_of_eq h3 (FMap.val_insert_of_ne _ hne.symm _)⟩
  | stop b Q' pq' hj hth ha' =>
    have hne : b ≠ a := by
      rintro rfl
      rw [show (T.thDel b).th.val b = none from FMap.val_erase_self _ _] at hth
      cases hth
    obtain ⟨T₁, h1, h2, h3⟩ := ha'.proof_thDel_down hm
    exact ⟨T₁, .stop b Q' pq' hj ((FMap.val_erase_of_ne _ hne).symm.trans hth) h1, h.proof_of_eq h3, h2,
      fun x hx => h3.trans hx, fun z hz => hz.proof_of_eq h3 (FMap.val_erase_of_ne _ hne.symm)⟩
  | gone b Q' pq' hj hth hpq' =>
    by_cases hne : b = a
    · subst hne
      have hr := hrun Q' (runTok_sub ⟨g', hj⟩)
      cases h with
      | stopped _ ha =>
        rw [ha] at hr
        cases hr
      | running hpq hQ ha =>
        obtain rfl : Q = Q' := (Prod.mk.inj (Option.some.inj (ha.symm.trans hr))).1
        obtain rfl : pq' = emp := hQ pq' hpq'
        subst hpq
        refine ⟨T.thIns b (Q, .stopped emp),
          .stop b Q emp hj hr (.stop b Q emp hr hpq' (join_comm (join_emp g'))),
          .stopped hpq' (FMap.val_insert_self _ _ _), Tbl.proof_thDel_thIns_self b _, fun x hx => ?_,
          fun z _ => ⟨fun Q₁ h₁ => ?_, fun _ _ _ => FMap.val_erase_self _ _⟩⟩
        · rw [hr] at hx
          cases hx
        · rw [show (T.thIns b (Q, .stopped emp)).th.val b = some (Q, .stopped emp) from
            FMap.val_insert_self _ _ _] at h₁
          cases h₁
    · exact ⟨T, .gone b Q' pq' hj ((FMap.val_erase_of_ne _ hne).symm.trans hth) hpq', h, rfl,
        fun x hx => hx, fun z hz => hz.proof_of_eq rfl (FMap.val_erase_of_ne _ (Ne.symm hne))⟩
  | node hl ha' =>
    obtain ⟨T₁, h1, h2, h3⟩ := ha'.proof_thDel_down hm
    refine ⟨T₁, .node hl h1, h.proof_of_eq h3, h2, fun x hx => h3.trans hx, fun z hz => ?_⟩
    rw [Lbl.adj_plain hl]
    exact hz.proof_of_eq h3 rfl

theorem proof_eact_up (h : Behind sem a Q pq T) {g g' y : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (hact : EAct sem T g l T₁ g') (hy : Join (hdl W a Q) g y) :
    EAct sem (T.thDel a) g l (T₁.thDel a) g' ∧ Behind sem a Q pq T₁ := by
  obtain ⟨e₀, he₀, -⟩ := h.proof_entry
  cases hact with
  | fork b Q' ha' hj =>
    obtain ⟨h1, h2⟩ := h.proof_act_up ha' hy (fun _ e => nomatch e)
    exact ⟨.fork b Q' h1 hj, h.proof_of_eq h2⟩
  | @stop _ _ g₁ _ b Q' pq' hj hth ha' =>
    obtain ⟨y', hy', -⟩ := join_assoc' hy hj
    by_cases hne : b = a
    · subst hne
      obtain ⟨Q'', hb, hpq', hj', rfl⟩ := ha'.stop_inv
      obtain rfl : Q'' = Q' := (Prod.mk.inj (Option.some.inj (hb.symm.trans hth))).1
      cases h with
      | stopped _ ha =>
        rw [ha] at hth
        cases hth
      | running hpq hQ ha =>
        obtain rfl : Q = Q'' := (Prod.mk.inj (Option.some.inj (ha.symm.trans hth))).1
        obtain rfl : pq' = emp := hQ pq' hpq'
        subst hpq
        obtain rfl : g' = g₁ := join_func (join_comm (join_emp g')) hj'
        rw [Tbl.proof_thDel_thIns_self]
        exact ⟨.gone b Q emp hj (FMap.val_erase_self _ _) hpq',
          .stopped hpq' (FMap.val_insert_self _ _ _)⟩
    · obtain ⟨h1, h2⟩ := h.proof_act_up ha' hy' (fun x e => hne (Lbl.stop.inj e).1)
      exact ⟨.stop b Q' pq' hj ((FMap.val_erase_of_ne _ hne).trans hth) h1, h.proof_of_eq h2⟩
  | gone b Q' pq' hj hth hpq' =>
    have hne : b ≠ a := by
      rintro rfl
      rw [he₀] at hth
      cases hth
    exact ⟨.gone b Q' pq' hj ((FMap.val_erase_of_ne _ hne).trans hth) hpq', h⟩
  | node hl ha' =>
    obtain ⟨h1, h2⟩ := h.proof_act_up ha' hy (fun x e => by subst e; exact hl)
    exact ⟨.node hl h1, h.proof_of_eq h2⟩

end Behind

theorem Cfg.proof_whole_env {σ : Cfg 𝔸 S W Fml X} {g g' f z z' : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ.part g') σ.slots z')
    (hj : Join g' f g) : Join z' f z := by
  obtain ⟨R, hR, hgR⟩ := hz.take Cfg.env_mem_slots
  obtain ⟨R', hR', hgR'⟩ := hz'.take Cfg.env_mem_slots
  obtain rfl : R' = R := BigJoin.func (hR'.congr fun i hi => by
    rw [Cfg.part_env σ g' g, Function.update_of_ne (Finset.ne_of_mem_erase hi)]) hR
  have h1 : Join g R' z := hgR
  have h2 : Join g' R' z' := hgR'
  obtain ⟨u, hu, huf⟩ := join_xchg hj h1
  obtain rfl := join_func h2 hu
  exact huf

theorem Move.proof_whole_runs {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z)
    (hz' : BigJoin (σ'.part g') σ'.slots z') :
    z'.2.2.2 = match l with
      | .node l₀ => (l₀.adj z).2.2.2
      | _ => z.2.2.2 := by
  cases hm with
  | quiet h =>
    obtain ⟨R, hR, hgR⟩ := hF.prod.take Cfg.env_mem_slots
    obtain ⟨R', hR', hgR'⟩ := hz'.take Cfg.env_mem_slots
    obtain rfl : R' = R := BigJoin.func (hR'.congr fun i hi => by
      rw [Cfg.part_env σ g' g, Function.update_of_ne (Finset.ne_of_mem_erase hi)]) hR
    have h1 : Join g.2 R'.2 z.2 := (show Join g R' z from hgR).2
    have h2 : Join g'.2 R'.2 z'.2 := (show Join g' R' z' from hgR').2
    rw [h] at h2
    exact congrArg (fun x => x.2.2) (join_func h1 h2).symm
  | @node _ l₀ T' hact hn =>
    show z'.2.2.2 = (l₀.adj z).2.2.2
    cases hact with
    | @fork _ _ g₁ _ b Q' ha' hj =>
      obtain ⟨z₁, hz₁, -, hzr, -⟩ := ha'.fitsAt hF (i := .env) Cfg.env_mem_slots
        (fun _ => by simp) (fun _ => by simp) rfl
      rw [← Cfg.part_env (σ.withTbl T') g g₁] at hz₁
      have hjz : Join z₁ (runTok W b Q') z' := Cfg.proof_whole_env hz' hz₁ hj
      have hn' : b ∉ z₁.2.2.2.dom := FMap.not_mem_dom_iff.2 (not_mem_of_join_runTok hjz)
      rw [join_func hjz (join_runTok_of_not_mem Q' hn'), hzr]
      rfl
    | @stop _ _ g₁ _ b Q' pq' hj hth ha' =>
      obtain ⟨Q'', hb, hpq', hj', rfl⟩ := ha'.stop_inv
      obtain ⟨g₂, hg₂, hj₂⟩ := join_assoc hj' hj
      have a1 : TAct sem σ.toTbl g (.stop b pq') (σ.toTbl.thIns b (Q'', .stopped pq')) g₂ :=
        .stop b Q'' pq' hb hpq' hj₂
      obtain ⟨z₁, hz₁, -, hzr, -⟩ := a1.fitsAt hF (i := .env) Cfg.env_mem_slots
        (fun _ => by simp) (fun _ => by simp) rfl
      rw [← Cfg.part_env (σ.withTbl (σ.toTbl.thIns b (Q'', .stopped pq'))) g g₂] at hz₁
      have hjz : Join z' (runTok W b Q') z₁ := Cfg.proof_whole_env hz₁ hz' hg₂
      rw [join_runTok_eq (join_comm hjz), hzr]
      rfl
    | gone b Q' pq' hj hth hpq' =>
      have hjz : Join z' (runTok W b Q') z := Cfg.proof_whole_env hF.prod hz' hj
      rw [join_runTok_eq (join_comm hjz)]
      rfl
    | node hl ha' =>
      obtain ⟨z₁, hz₁, -, hzr, -⟩ := ha'.fitsAt hF (i := .env) Cfg.env_mem_slots
        (fun _ => by simp) (fun _ => by simp) rfl
      rw [← Cfg.part_env (σ.withTbl T') g g'] at hz₁
      obtain rfl := hz₁.func hz'
      rw [Lbl.adj_plain hl]
      exact hzr
  | cont ho hr hj =>
    exact congrArg (fun x => x.2.2.2) ((Cfg.bigJoin_cont hF.prod ho hr hj).func hz').symm

namespace Behind

variable {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p₀ p p' : Part 𝔸 W Fml} {tk : FMap 𝔸 Fml}
  {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest g z : Part 𝔸 W Fml}

theorem proof_fits_up (h : Behind sem a Q pq T) (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    (hF : FitsAt sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z) :
    ∃ z', FitsAt sem (⟨T.thDel a, FMap.single t (c', p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z' ∧
      z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨l, hl, hact⟩ := h.proof_tact hj hj'
  obtain ⟨z', hz', e⟩ := TAct.fitsAt_thr_fst
    (σ := (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)) hact hl hF
    (FMap.val_single_self _ _) c'
  rw [one_setThr] at hz'
  exact ⟨z', hz', e⟩

theorem proof_fits_down (h : Behind sem a Q pq T) (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    (hF : FitsAt sem (⟨T.thDel a, FMap.single t (c, p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z)
    (hr : RunOk T a z) :
    ∃ z', FitsAt sem (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z' ∧
      z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨e₀, he₀, hpe⟩ := h.proof_entry
  have ht : (⟨T.thDel a, FMap.single t (c, p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).pool.val t =
      some (c, p') := FMap.val_single_self _ _
  have hi := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := Cfg.take_thr hF.prod ht
  have hna : (T.thDel a).th.val a = none := FMap.val_erase_self _ _
  have hz : a ∉ z.2.1.dom := FMap.not_mem_dom_iff.2 (by
    have := hF.agree.hdls a
    rw [show (Cfg.toTbl _).th.val a = none from hna] at this
    exact this)
  obtain ⟨y, hy, hyq⟩ := join_assoc hj' hpE
  obtain ⟨x, hx, hxy⟩ := join_xchg hyq (join_hdl_of_not_mem Q hz)
  obtain rfl := join_func hj hx
  refine ⟨((z.1, z.2.1.insert a ⟨Q⟩, z.2.2) : Part 𝔸 W Fml), ⟨?_, ⟨fun b => ?_, hF.agree.cells, fun b Q' hb => ?_, fun b Q' x hb => ?_⟩,
    ⟨hF.good.free, fun b Q' x hb => ?_, hF.good.precise⟩, hF.out⟩, rfl, rfl⟩
  · have hjs : Slot.ent a ∉ (⟨T.thDel a, FMap.single t (c, p'), tk, out, rest⟩ :
        Cfg 𝔸 S W Fml X).slots := by
      rw [Cfg.ent_mem_slots]
      exact FMap.not_mem_dom_iff.2 hna
    have key := BigJoin.add2 hi hjs hE hy hxy
    have e1 := one_setThr (X := X) (S := S) (T.thDel a) ((T.thDel a).thIns a (Q, e₀)) t (c, p')
      tk out rest c' p
    conv_rhs at e1 => rw [Tbl.proof_thIns_thDel, Tbl.proof_thIns_self he₀]
    rw [← e1, Cfg.part_setThr, Cfg.slots_setThr, Cfg.part_thIns, Cfg.slots_thIns,
      Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hi),
      show ((Q, e₀) : Fml × ThrE (Part 𝔸 W Fml)).2.part = pq from hpe]
    exact key
  · show (z.2.1.insert a ⟨Q⟩).val b = (T.th.val b).map fun e => (⟨e.1⟩ : Excl Fml)
    by_cases hb : b = a
    · subst hb
      rw [he₀]
      exact FMap.val_insert_self _ _ _
    · have h1 := hF.agree.hdls b
      rw [show (Cfg.toTbl _).th.val b = T.th.val b from FMap.val_erase_of_ne _ hb] at h1
      exact (FMap.val_insert_of_ne _ hb _).trans h1
  · by_cases hba : b = a
    · subst hba
      exact hr.1 Q' hb
    · exact hF.agree.runs b Q' ((FMap.val_erase_of_ne _ hba).trans hb)
  · by_cases hba : b = a
    · subst hba
      exact hr.2 Q' x hb
    · exact hF.agree.stopped b Q' x ((FMap.val_erase_of_ne _ hba).trans hb)
  · by_cases hba : b = a
    · subst hba
      cases h with
      | stopped hpq ha =>
        obtain ⟨rfl, e⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
        cases e
        exact hpq
      | running _ _ ha =>
        rw [show (Cfg.toTbl _).th.val b = _ from ha] at hb
        cases hb
    · exact hF.good.stopped b Q' x ((FMap.val_erase_of_ne _ hba).trans hb)

end Behind

theorem FitsAt.proof_join {σ : Cfg 𝔸 S W Fml X} {g z p p₀ pq : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {Q Q' : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (hj : Join p₀ (hdl W a Q) p)
    (ha : σ.th.val a = some (Q', .stopped pq)) :
    Q' = Q ∧ ∃ y, Join p₀ pq y ∧ TAct sem σ.toTbl p (.join a pq) (σ.toTbl.thDel a) y := by
  have hi : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := Cfg.take_thr hF.prod ht
  have hjs : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
  obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hjs⟩)
  rw [Cfg.part_ent_of ha] at hje
  have hz : z.2.1.val a = some ⟨Q'⟩ := by rw [hF.agree.hdls, ha]; rfl
  have hz' : z.2.1.val a = some ⟨Q⟩ := hdl_sub (Sub.trans ⟨p₀, hj⟩ ⟨E, join_comm hpE⟩)
  obtain rfl : Q' = Q := Excl.mk.inj (Option.some.inj (hz.symm.trans hz'))
  obtain ⟨y, hy, -⟩ := join_xchg hj hpE
  obtain ⟨x, hx, -⟩ := join_assoc' hy hje
  exact ⟨rfl, x, hx, .join a Q' pq hj ha hx⟩

theorem FitsAt.proof_detach {σ : Cfg 𝔸 S W Fml X} {g z p p₀ : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp) :
    ∃ e : ThrE (Part 𝔸 W Fml), σ.th.val a = some (Q, e) ∧ e.part = emp ∧
      TAct sem σ.toTbl p (.detach a) (σ.toTbl.thDel a) p₀ := by
  obtain ⟨E, -, hpE⟩ := Cfg.take_thr hF.prod ht
  have hz : z.2.1.val a = some ⟨Q⟩ := hdl_sub (Sub.trans ⟨p₀, hj⟩ ⟨E, join_comm hpE⟩)
  rw [hF.agree.hdls] at hz
  cases hth : σ.th.val a with
  | none => rw [hth] at hz; cases hz
  | some e =>
    obtain ⟨Q', e⟩ := e
    rw [hth] at hz
    obtain rfl : Q' = Q := Excl.mk.inj (Option.some.inj hz)
    have he : e.part = emp := by
      cases e with
      | running => rfl
      | stopped x => exact hQ x (hF.good.stopped a Q' x hth)
    exact ⟨e, rfl, he, .detach a Q' e hj hQ hth he⟩

theorem Behind.proof_of_fit {σ : Cfg 𝔸 S W Fml X} {g z p p₀ : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp) : Behind sem a Q emp σ.toTbl := by
  obtain ⟨e, he, hpe, -⟩ := hF.proof_detach ht hj hQ
  cases e with
  | running => exact .running rfl hQ he
  | stopped x =>
    obtain rfl : x = emp := hpe
    exact .stopped (hF.good.stopped a Q _ he) he

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- The thread is at another node, or at a result: this is not its step. -/
local macro "not_at " ht:ident hs:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _
        (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_join_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .join, a⟩ κ, p)) :
    ∃ (pq p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = supp pq ∧
      TAct sem σ.toTbl p (.join a pq) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' := by
  cases h with
  | @join a₁ κ₁ p₁ pq p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨pq, p', T', rfl, rfl, hact, rfl⟩
  | ret ht => not_at ht hs
  | base ht _ _ _ _ => not_at ht hs
  | fork ht _ _ _ _ _ _ _ _ => not_at ht hs
  | stop ht _ _ _ => not_at ht hs
  | stopRest ht _ _ _ _ => not_at ht hs
  | detach ht _ => not_at ht hs
  | newlock ht _ => not_at ht hs
  | acquire ht _ => not_at ht hs
  | release ht _ => not_at ht hs
  | destroy ht _ => not_at ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_detach_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .detach, a⟩ κ, p)) :
    ∃ (p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = ∅ ∧
      TAct sem σ.toTbl p (.detach a) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' := by
  cases h with
  | @detach a₁ κ₁ p₁ p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨p', T', rfl, rfl, hact, rfl⟩
  | ret ht => not_at ht hs
  | base ht _ _ _ _ => not_at ht hs
  | fork ht _ _ _ _ _ _ _ _ => not_at ht hs
  | stop ht _ _ _ => not_at ht hs
  | stopRest ht _ _ _ _ => not_at ht hs
  | join ht _ => not_at ht hs
  | newlock ht _ => not_at ht hs
  | acquire ht _ => not_at ht hs
  | release ht _ => not_at ht hs
  | destroy ht _ => not_at ht hs

section Moves

variable {E : Env 𝔸 W Fml X} {a : 𝔸} {Q : Fml} {pq p₀ p p' : Part 𝔸 W Fml} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem EMove.proof_behind_up (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q} (hD : D' ⊆ D) (hB : Behind sem a Q pq T) {acc : Bool}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q) acc u') :
    ∃ (D₁ D₁' : Finset 𝔸) (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml)
      (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)) (q₁ : E.Q),
      u' = (D₁, ⟨T₁, FMap.single t (c, p), tk₁, out₁, rest⟩, q₁) ∧ D ⊆ D₁ ∧ D₁' ⊆ D₁ ∧
      Behind sem a Q pq T₁ ∧
      (sys M sem E).move (D', ⟨T.thDel a, FMap.single t (c', p'), tk, out, rest⟩, q) acc
        (D₁', ⟨T₁.thDel a, FMap.single t (c', p'), tk₁, out₁, rest⟩, q₁) := by
  cases hm with
  | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
    obtain ⟨z', hF', ez, -⟩ := hB.proof_fits_up (c' := c') hj hj' hF
    obtain ⟨x, hx⟩ := hF.join_env (join_comm (join_emp (E.part q)))
      (show (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).pool.val t = some (c, p)
        from FMap.val_single_self _ _)
    obtain ⟨y, hy, -⟩ := join_xchg (join_comm hj) hx
    have hd' : Disjoint B (D' ∪ supp z'.1) := by
      rw [ez]
      exact hd.mono_right (Finset.union_subset_union_left hD)
    have hsub : D' ∪ N ∪ supp z'.1 ⊆ D ∪ N ∪ supp z.1 := by
      rw [ez]
      exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    have key : ∀ (g g' y : Part 𝔸 W Fml), Join (hdl W a Q) g y →
        Move sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l σ₁ g' →
        ∃ (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml) (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)),
        σ₁ = ⟨T₁, FMap.single t (c, p), tk₁, out₁, rest⟩ ∧ Behind sem a Q pq T₁ ∧
        Move sem (⟨T.thDel a, FMap.single t (c', p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l
          ⟨T₁.thDel a, FMap.single t (c', p'), tk₁, out₁, rest⟩ g' := by
      intro g g' y hy hmv
      cases hmv with
      | quiet h => exact ⟨T, tk, out, rfl, hB, .quiet h⟩
      | @node _ l₀ T' h hn =>
        obtain ⟨h1, h2⟩ := hB.proof_eact_up (show EAct sem T g l₀ T' g' from h) hy
        exact ⟨_, tk, out, rfl, h2, .node h1 hn⟩
      | cont ho hr hj => exact ⟨T, _, _, rfl, hB, .cont ho hr hj⟩
    obtain ⟨T₁, tk₁, out₁, rfl, hB₁, hmv'⟩ := key _ _ y hy hmv
    obtain ⟨z₂, hF₂⟩ := hfit'
    obtain ⟨z₂', hF₂', -⟩ := hB₁.proof_fits_up (c' := c') hj hj' hF₂
    exact ⟨_, _, T₁, tk₁, out₁, q', rfl, Finset.subset_union_left.trans Finset.subset_union_left,
      hsub, hB₁, EMove.mk hF' hmE hmv' ⟨z₂', hF₂'⟩ hd'⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem EMove.proof_ahead_down (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B)
    (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q} (hD : D' ⊆ D) (haD : a ∈ D) (hB : Behind sem a Q pq T)
    (hFv : Fits sem (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q))
    {acc : Bool} {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D, ⟨T.thDel a, FMap.single t (c, p'), tk, out, rest⟩, q) acc u') :
    ∃ (D₁ D₁' : Finset 𝔸) (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml)
      (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)) (q₁ : E.Q),
      u' = (D₁, ⟨T₁.thDel a, FMap.single t (c, p'), tk₁, out₁, rest⟩, q₁) ∧ D ⊆ D₁ ∧ D₁' ⊆ D₁ ∧
      Behind sem a Q pq T₁ ∧
      (∀ x, T.th.val a = some (Q, .stopped x) → T₁.th.val a = some (Q, .stopped x)) ∧
      Fits sem (⟨T₁, FMap.single t (c', p), tk₁, out₁, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q₁) ∧
      (sys M sem E).move (D', ⟨T, FMap.single t (c', p), tk, out, rest⟩, q) acc
        (D₁', ⟨T₁, FMap.single t (c', p), tk₁, out₁, rest⟩, q₁) := by
  cases hm with
  | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
    obtain ⟨zv, hFv⟩ := hFv
    obtain ⟨z', hF', ez, er⟩ := hB.proof_fits_up (c' := c) hj hj' hFv
    obtain rfl : z' = z := hF'.prod.func hF.prod
    have hrz : RunOk T a z' :=
      ⟨fun Q' h' => by rw [er]; exact hFv.agree.runs a Q' h',
        fun Q' x h' => by rw [er]; exact hFv.agree.stopped a Q' x h'⟩
    have hma : a ∉ l.made := fun h' =>
      Finset.disjoint_left.1 hd (hfr _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ haD)
    have hd' : Disjoint B (D' ∪ supp zv.1) := by
      rw [← ez]
      exact hd.mono_right (Finset.union_subset_union_left hD)
    have hsub : D' ∪ N ∪ supp zv.1 ⊆ D ∪ N ∪ supp z'.1 := by
      rw [← ez]
      exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    have hrun : ∀ Q', (E.part q).2.2.2.val a = some ⟨Q'⟩ → T.th.val a = some (Q', .running) := by
      intro Q' hg
      have hw := Cfg.env_whole hFv.prod hg
      obtain ⟨e₀, he₀, -⟩ := hB.proof_entry
      cases e₀ with
      | running =>
        obtain rfl : Q = Q' :=
          Excl.mk.inj (Option.some.inj ((hFv.agree.runs a Q he₀).symm.trans hw))
        exact he₀
      | stopped x =>
        rw [hFv.agree.stopped a Q x he₀] at hw
        cases hw
    have key : ∀ (g g' : Part 𝔸 W Fml),
        (∀ Q', g.2.2.2.val a = some ⟨Q'⟩ → T.th.val a = some (Q', .running)) →
        FitsAt sem (⟨T.thDel a, FMap.single t (c, p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z' →
        Move sem (⟨T.thDel a, FMap.single t (c, p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l σ₁ g' →
        ∃ (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml) (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)),
        σ₁ = ⟨T₁.thDel a, FMap.single t (c, p'), tk₁, out₁, rest⟩ ∧ Behind sem a Q pq T₁ ∧
        (∀ x, T.th.val a = some (Q, .stopped x) → T₁.th.val a = some (Q, .stopped x)) ∧
        (∀ z₂, BigJoin (σ₁.part g') σ₁.slots z₂ → RunOk T₁ a z₂) ∧
        Move sem (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l
          ⟨T₁, FMap.single t (c', p), tk₁, out₁, rest⟩ g' := by
      intro g g' hrun hF hmv
      have hw := fun z₂ hz₂ => hmv.proof_whole_runs hF (z' := z₂) hz₂
      cases hmv with
      | quiet h =>
        exact ⟨T, tk, out, rfl, hB, fun x hx => hx,
          fun z₂ hz₂ => hrz.proof_of_eq rfl (by rw [hw z₂ hz₂]), .quiet h⟩
      | @node _ l₀ T' h hn =>
        obtain ⟨T₁, h1, h2, rfl, h3, h4⟩ :=
          hB.proof_eact_down (show EAct sem (T.thDel a) g l₀ T' g' from h) hma hrun
        exact ⟨T₁, tk, out, rfl, h2, h3,
          fun z₂ hz₂ => (h4 z' hrz).proof_of_eq rfl (by rw [hw z₂ hz₂]), .node h1 hn⟩
      | cont ho hr hj =>
        exact ⟨T, _, _, rfl, hB, fun x hx => hx,
          fun z₂ hz₂ => hrz.proof_of_eq rfl (by rw [hw z₂ hz₂]), .cont ho hr hj⟩
    obtain ⟨T₁, tk₁, out₁, rfl, hB₁, hst, hr₂, hmv'⟩ := key _ _ hrun hF hmv
    obtain ⟨z₂, hF₂⟩ := hfit'
    obtain ⟨z₂', hF₂', -⟩ := hB₁.proof_fits_down (c' := c') hj hj' hF₂ (hr₂ z₂ hF₂.prod)
    exact ⟨_, _, T₁, tk₁, out₁, q', rfl, Finset.subset_union_left.trans Finset.subset_union_left,
      hsub, hB₁, hst, ⟨z₂', hF₂'⟩, EMove.mk hFv hmE hmv' ⟨z₂', hF₂'⟩ hd'⟩

end Moves

end Pool

end SSA
