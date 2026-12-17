module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStepOwn.lean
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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.NodeOf.bind {X X' : Type u} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') (k : X → Tree (thrSigF 𝔸 Fml S).R X') :
    NodeOf (c.bind k) l B N (c'.bind k) := by
  cases h <;> rw [Tree.bind_node] <;> constructor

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

private theorem back_cellFree {gh : BkGh 𝔸} {D U : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {g z : Part 𝔸 W Fml} {n : 𝔸}
    (hLib : BackLib fz U gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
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
    have e : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env).2.2.1.val n =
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
    (hB : LzBackT M sem E fz bs gh D σ g x D' σ' x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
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
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBackT M sem E fz bs (gh.made B) (D ∪ N ∪ supp z.1) σ₁ g x D'' σ'' x'' := by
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
      have hcD : (bdPerm pre)⁻¹ m ∈ D := hInv.seenD hc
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
  have hpart : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part
      (⟨σ₂', g₁', x'.env, x'.free \ B, x'.priv ∪ B⟩ : LibSt 𝔸 S W Fml Y E.Q) =
      (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x' := hstrip
  have hF'' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part
      (⟨σ₂', g₁', x'.env, x'.free \ B, x'.priv ∪ B⟩ : LibSt 𝔸 S W Fml Y E.Q)) z' := by
    rw [hpart]
    exact hF'
  have hmv : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D', σ', x') false
      (D' ∪ N ∪ supp z'.1, σ', ⟨σ₂', g₁', x'.env, x'.free \ B, x'.priv ∪ B⟩) :=
    EMove.mk hF' (Or.inl ⟨hlb, fun h => absurd h (by simp)⟩) (Move.quiet (by rw [hpart]))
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
    · exact h' (hInv.seenD (FMap.dom_subset_of_supports hTsupp.1 h))
  have hnth : n ∉ x.pool.th.dom := fun h => by
    rcases hnD with h' | h'
    · exact Finset.disjoint_left.1 hInv.pcApart h' (by simp [h])
    · exact h' (hInv.seenD (FMap.dom_subset_of_supports hTsupp.2 h))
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
  refine ⟨_, _, _, Sys.Reach.move hmv, pre, hbs, hP, ⟨hPool.pool, hPool.tok, hPool.out, ?_⟩,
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
    (hB : LzBackT M sem E fz bs gh D σ g x D' σ' x')
    (hInv' : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
      (E.part x.env.env))
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDq : Supports (↑D : Set 𝔸) x)
    (hfit : FitsAt sem σ g z) (hzD : supp z.1 ⊆ D) (hd : Disjoint B (D ∪ supp z.1))
    (hout : σ.out = FMap.empty)
    (hfork : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p))
    (hst : Step M sem σ g t B N σ₁) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBackT M sem E fz bs (gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) σ₁ g x D'' σ'' x'' := by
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
      supports_iff_supp.2 (H.named.supp_part (hInv'.seenG.trans hInv'.seenD) hDoenv)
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
    obtain ⟨T₂, hact₂, hT₂l, hT₂t⟩ := hact.lift (T₂ := x'.pool.toTbl)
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
      (To := x.env.pool.toTbl) (B := {a}) hLib.lk hLib.th hT₂l hT₂t (fun m hm => hact.val_ne hm)
      (Finset.mem_union_right _ (Finset.mem_singleton_self a)) subset_rfl
    have hdom : (T'.lk.dom ∪ T'.th.dom) \ (σ.lk.dom ∪ σ.th.dom) = {a} :=
      hact.dom_new fun m hm => by
        have e : m = a := by simpa [Lbl.made] using hm
        subst e
        exact ⟨FMap.not_mem_dom_iff.2 hfσ.2.2.2.1, FMap.not_mem_dom_iff.2 hfσ.2.2.2.2⟩
    show ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBackT M sem E fz bs (gh.made ((T'.lk.dom ∪ T'.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ {a} ∪ supp z.1) ((((σ.setThr a (κ₀ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
          (κ₀ (Sum.inl a)) pp').setTok a Q₀) g x D'' σ'' x''
    rw [hdom]
    refine back_own_core H ⟨pre, hbs, hP', hPool, hTbl, hLib, hHeap, hD', hF'⟩ hInv' hDσ hDq hfit
      hzD hBD hout Finset.subset_union_right subset_rfl subset_rfl
      (Finset.mem_union_right _ (Finset.mem_singleton_self a))
      (fun _ => ⟨hfσ.2.2.2.1, hfσ.2.2.2.2⟩)
      (fun m hm => (hact.val_ne hm).1) (fun m hm => (hact.val_ne hm).2) hst₂ hna hg₁' hstrip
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
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {P Q : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml}
    (hfork : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) :
    BackStepAt M sem E fz own G Rs bs gh D σ q z t B N σ₁ := by
  intro D' σ' x' hB hInv hK _ hfit hst hd _ hout _ _ _
  exact back_fork_x H hB hInv hK.pool
    (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state) hfit
    (Known.supp_whole hK hfit) hd hout hfork hst

private theorem back_tact_own_x (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {t : 𝔸} {B N : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Z} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBackT M sem E fz bs gh D σ g x D' σ' x')
    (hInv' : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
      (E.part x.env.env))
    (hDσ : Supports (↑D : Set 𝔸) σ) (hDq : Supports (↑D : Set 𝔸) x)
    (hfit : FitsAt sem σ g z) (hzD : supp z.1 ⊆ D) (hd : Disjoint B (D ∪ supp z.1))
    (hout : σ.out = FMap.empty)
    (ht : σ.pool.val t = some (c, p)) (hn : NodeOf c l B N c')
    (hact : TAct sem σ.toTbl p l T' p') (hin : l.made ≠ ∅ ∨ (Lbl.ent l) ∈ gh.Pc) :
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBackT M sem E fz bs (gh.made ((((σ.withTbl T').setThr t c' p').lk.dom ∪
        ((σ.withTbl T').setThr t c' p').th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) ((σ.withTbl T').setThr t c' p') g x D'' σ'' x'' := by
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
    supports_iff_supp.2 (H.named.supp_part (hInv'.seenG.trans hInv'.seenD) hDoenv)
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
  obtain ⟨T₂, hact₂, hT₂l, hT₂t⟩ := hact.lift (T₂ := x'.pool.toTbl) hentT.1 hentT.2
  -- the thread in the merged pool
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hto : x.env.pool.pool.val t = none :=
    FMap.not_mem_dom_iff.1 fun h => Finset.disjoint_left.1 hInv'.libThr h htm
  have ht₂ : x'.pool.pool.val t = some (Tree.bind c fun z => Tree.ret (fz z), p) := by
    rw [hLib.pool, hto, ht]; rfl
  have htm₂ : t ∈ x'.pool.pool.dom := FMap.mem_dom_of_eq_some ht₂
  have hst₂ := Step.of_nodeOf (M := M) (g := E.part x'.env) ht₂ (hn.bind _) hact₂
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
  obtain ⟨z₂, hz₂, hstr, -⟩ := hact₂.prodAt (σ := x'.pool) hprod (i := .thr t)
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
    (To := x.env.pool.toTbl) hLib.lk hLib.th hT₂l hT₂t (fun m hm => hact.val_ne hm) hent hBn
  have hdom : ((((σ.withTbl T').setThr t c' p').lk.dom ∪ ((σ.withTbl T').setThr t c' p').th.dom) \
      (σ.lk.dom ∪ σ.th.dom)) = B := by
    refine (hact.dom_new fun m hm => ?_).trans hmade
    have hf := Cfg.fresh_of_supports hDσ (Finset.disjoint_left.1 hBD (hmade ▸ hm))
    exact ⟨FMap.not_mem_dom_iff.2 hf.2.2.2.1, FMap.not_mem_dom_iff.2 hf.2.2.2.2⟩
  rw [hdom]
  refine back_own_core H ⟨pre, hbs, hP, hPool, hTbl, hLib, hHeap, hD', hF'⟩ hInv' hDσ hDq hfit
    hzD hBD hout (hn.learnt_sub hDσ hact) hn.made_sub hBn hent hnB
    (fun m hm => (hact.val_ne hm).1) (fun m hm => (hact.val_ne hm).2) hst₂ hna hg₁' hstrip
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
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Z} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hn : NodeOf c l B N c')
    (hact : TAct sem σ.toTbl p l T' p') (hσ₁ : σ₁ = (σ.withTbl T').setThr t c' p')
    (hin : l.made ≠ ∅ ∨ (Lbl.ent l) ∈ gh.Pc) :
    BackStepAt M sem E fz own G Rs bs gh D σ q z t B N σ₁ := by
  intro D' σ' x' hB hInv hK _ hfit _ hd _ hout _ _ _
  subst hσ₁
  exact back_tact_own_x H hB hInv hK.pool
    (supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state) hfit
    (Known.supp_whole hK hfit) hd hout ht hn hact hin

end

end SSA.V292a0645.SC.Pool
