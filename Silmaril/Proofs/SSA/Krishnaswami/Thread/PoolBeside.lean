module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBeside.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBeside.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

theorem Sys.proof_ext' {St : Type*} {U V : Sys St} (h₁ : U.step = V.step) (h₂ : U.move = V.move)
    (h₃ : U.bot = V.bot) : U = V := by
  cases U
  cases V
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rfl

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem NodeOf.proof_new_eq {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    (h : NodeOf c l B N c') : l.new = ∅ := by
  cases h <;> rfl

theorem NodeOf.proof_plain {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    (h : NodeOf c l B N c') : l.plain := by
  cases h <;> trivial

theorem Move.proof_out_disj {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hd : Disjoint σ.pool.dom σ.out.dom) :
    Disjoint σ'.pool.dom σ'.out.dom := by
  cases h with
  | quiet _ => exact hd
  | node _ _ => exact hd
  | cont _ _ _ => exact hd.mono_right (Finset.erase_subset _ _)

theorem proof_side_setThr {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' g g₁ g₁' : Part 𝔸 W Fml} (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hs₂ : σ₂.pool.val s = some (c, p))
    (hside' : BigJoin ((σ₂.setThr s c' p').part g) (σ₂.setThr s c' p').slots g₁') :
    ∃ R, Join p R g₁ ∧ Join p' R g₁' := by
  obtain ⟨R, hR, hj⟩ := Cfg.take_thr hside hs₂
  obtain ⟨R', hR', hj'⟩ := Cfg.take_thr hside' (FMap.val_insert_self _ _ _)
  obtain rfl := (Cfg.setThr_others.1 hR').func hR
  exact ⟨R', hj, hj'⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_of_nodeOf {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} {T' : Tbl 𝔸 W Fml} (ht : σ.pool.val t = some (c, p))
    (hn : NodeOf c l B N c') (hact : TAct sem σ.toTbl p l T' p') :
    Step M sem σ g t B N ((σ.withTbl T').setThr t c' p') := by
  cases hn with
  | join => exact Step.join ht hact
  | detach => exact Step.detach ht hact
  | newlock => exact Step.newlock ht hact
  | acquire => exact Step.acquire ht hact
  | release => exact Step.release ht hact
  | destroy => exact Step.destroy ht hact

omit [Nominal 𝔸 X] in
theorem BStep.proof_ids {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ s B N l σ₂') :
    σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ N := by
  intro a ha
  cases h with
  | base hs₂ _ _ _ _ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
    rcases ha with (rfl | ha) | ha <;> tauto
  | fork hs₂ _ _ _ _ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    simp only [Cfg.setThr, Cfg.setTok, FMap.dom_insert, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at ha ⊢
    rcases ha with (rfl | rfl | ha) | ha <;> tauto
  | stop hs₂ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union, Finset.mem_erase]
      at ha ⊢
    tauto
  | stopRest hs₂ _ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    tauto
  | ret hs₂ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert] at ha ⊢
    rcases ha with ha | rfl | ha <;> tauto
  | node hs₂ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
    rcases ha with (rfl | ha) | ha <;> tauto

omit [Nominal 𝔸 X] in
theorem proof_sys_beside (E : Env 𝔸 W Fml X) (F : E.Q → Prop) :
    sys M sem (E.beside M sem F) = (W3 M sem E).apart fun v => F v.2.2.2.2 := by
  refine Sys.proof_ext' rfl ?_ rfl
  funext s acc s'
  apply propext
  constructor
  · intro h
    cases h with
    | mk hF hm hmv hfit hd =>
      rcases hm with ⟨hb, hacc⟩ | hm
      · exact Or.inl ⟨EMove.mk hF hb hmv hfit hd, hacc⟩
      · exact Or.inr (EMove.mk hF hm hmv hfit hd)
  · rintro (⟨h, hacc⟩ | h)
    · cases h with
      | mk hF hm hmv hfit hd =>
        exact EMove.mk (part := (E.beside M sem F).part) hF (Or.inl ⟨hm, hacc⟩) hmv hfit hd
    · cases h with
      | mk hF hm hmv hfit hd =>
        exact EMove.mk (part := (E.beside M sem F).part) hF (Or.inr hm) hmv hfit hd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_split_left {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (hsp : Split σ σ₁ σ₂)
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hs₁ : σ₁.pool.val s = some (c, p)) :
    ∃ σ₁', Step M sem σ₁ g₁ s B N σ₁' ∧ Split σ' σ₁' σ₂ := by
  have hn₂ : σ₂.pool.val s = none := hsp.pool.right_none hs₁
  have ho₂ : σ₂.out.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 hF.out h.mem_pool (hsp.out_sub_right hm)
  have hk₂ : σ₂.tok.val s = none := hsp.tokR s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₁))
  refine h.carry (Split.carries σ₂) hsp ⟨hn₂, ho₂, hk₂⟩ hsp.tbl
    (hs₁.trans (hsp.pool.left hs₁).symm) (hsp.tok_left (FMap.mem_dom_of_eq_some hs₁)) ?_ ?_ ?_
  · intro e he
    exact Cfg.prod_dropThr.1 (((hsp.dropThr_left hn₂).prod_iff hside).1 (Cfg.prod_dropThr.2 he))
  · intro a z₀ _ hap hao hz₀ haz
    exact ⟨fun hm => hap (hsp.pool_sub_left hm), fun hm => hao (hsp.out_sub_left hm),
      FMap.not_mem_dom_iff.1 fun hm => hap (hsp.pool_sub_right hm),
      FMap.not_mem_dom_iff.1 fun hm => hao (hsp.out_sub_right hm),
      hsp.tok_right_none hz₀ haz⟩
  · intro c₁ p₁ r' _ hr
    obtain ⟨pr₁, hpr₁, hj⟩ := join_assoc' hr hsp.rest
    exact ⟨pr₁, hpr₁, (hsp.dropThr_left hn₂).setRest_left hj⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_merge_left {σ σ₁ σ₁' σ₂ : Cfg 𝔸 S W Fml X} {g g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ₁ g₁ s B N σ₁') (hsp : Split σ σ₁ σ₂)
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    (hids : Disjoint B (σ₂.pool.dom ∪ σ₂.out.dom)) :
    ∃ σ', Step M sem σ g s B N σ' ∧ Split σ' σ₁' σ₂ := by
  obtain ⟨⟨c, p⟩, hs₁⟩ := FMap.mem_dom_iff.1 h.mem_pool
  have hs : σ.pool.val s = some (c, p) := hsp.pool.left hs₁
  have hn₂ : σ₂.pool.val s = none := hsp.pool.right_none hs₁
  have ho₂ : σ₂.out.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hs) (hsp.out_sub_right hm)
  have hk₂ : σ₂.tok.val s = none := hsp.tokR s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₁))
  refine h.carry (R := fun σ₁ σ => Split σ σ₁ σ₂) (Split.carries σ₂).flip hsp ⟨hn₂, ho₂, hk₂⟩
    hsp.tbl.symm (hs.trans hs₁.symm) (hsp.tok_left (FMap.mem_dom_of_eq_some hs₁)).symm ?_ ?_ ?_
  · intro e he
    exact Cfg.prod_dropThr.1 (((hsp.dropThr_left hn₂).prod_iff hside).2 (Cfg.prod_dropThr.2 he))
  · intro a z₀ hB hap hao hz₀ haz
    subst hB
    have ha₂ : a ∉ σ₂.pool.dom ∪ σ₂.out.dom := Finset.disjoint_singleton_left.1 hids
    rw [Finset.mem_union, not_or] at ha₂
    refine ⟨fun hm => (hsp.pool.mem_dom.1 hm).elim hap ha₂.1,
      fun hm => (hsp.out.mem_dom.1 hm).elim hao ha₂.2,
      FMap.not_mem_dom_iff.1 ha₂.1, FMap.not_mem_dom_iff.1 ha₂.2, ?_⟩
    cases hQ : σ₂.tok.val a with
    | none => rfl
    | some Q' =>
      exact absurd (FMap.mem_dom_of_eq_some (Cfg.env_whole hz₀ (Cfg.tok_whole hside hQ))) haz
  · intro c₁ p₁ r' hs₁' hr
    obtain ⟨r'', hr''⟩ := bigJoin_join (i := Slot.thr s) (j := Slot.rest)
      (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs)) Cfg.rest_mem_slots (by simp) hF.prod
    rw [Cfg.part_thr_of (hsp.pool.left hs₁')] at hr''
    obtain ⟨pr₁, hpr₁, hj⟩ := join_assoc' hr'' hsp.rest
    obtain rfl := join_func hr hpr₁
    exact ⟨r'', hr'', (hsp.dropThr_left hn₂).setRest_left hj⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_split_right_node {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} {T' : Tbl 𝔸 W Fml} (hsp : Split σ σ₁ σ₂)
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hs₂ : σ₂.pool.val s = some (c, p))
    (hn : NodeOf c l B N c') (hact : TAct sem σ.toTbl p l T' p')
    (hfit' : Fits sem ((σ.withTbl T').setThr s c' p') g) :
    ∃ g₁', BigJoin ((σ₂.setThr s c' p').part g) (σ₂.setThr s c' p').slots g₁' ∧
      Move sem σ₁ g₁ (.node l) (σ₁.withTbl T') g₁' ∧
      Split ((σ.withTbl T').setThr s c' p') (σ₁.withTbl T') (σ₂.setThr s c' p') := by
  have hn₁ : σ₁.pool.val s = none := hsp.pool.left_none hs₂
  have hk₁ : σ₁.tok.val s = none := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
  have hsp' := (hsp.withTbl T').setThr_right hn₁ hk₁ c' p'
  obtain ⟨z', hF'⟩ := hfit'
  obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
  obtain ⟨R, hpR, hpR'⟩ := proof_side_setThr hside hs₂ hside'
  have hact' : TAct sem σ₁.toTbl g₁ l T' g₁' := by
    rw [hsp.tbl]
    exact hact.frame hpR hpR'
  exact ⟨g₁', hside', .node (.node hn.proof_plain hact')
    (by rw [hn.proof_new_eq]; exact Finset.disjoint_empty_left _), hsp'⟩

theorem Step.proof_split_right (hW : NomSepAlg.W1 𝔸 W) {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hsafe : M.SafeD sem Q Sp D c p)
    (hd : Disjoint B D) (hs₂ : σ₂.pool.val s = some (c, p)) :
    ∃ σ₂' g₁' l σ₁', BStep M sem σ₂ s B N l σ₂' ∧ BigJoin (σ₂'.part g) σ₂'.slots g₁' ∧
      Move sem σ₁ g₁ l σ₁' g₁' ∧ Split σ' σ₁' σ₂' := by
  have hs : σ.pool.val s = some (c, p) := hsp.pool.right hs₂
  have hn₁ : σ₁.pool.val s = none := hsp.pool.left_none hs₂
  have hsm₂ : s ∈ σ₂.pool.dom := FMap.mem_dom_of_eq_some hs₂
  have hk₁ : σ₁.tok.val s = none := hsp.tokL s (Finset.mem_union_left _ hsm₂)
  have hfit' : Fits sem σ' g := h.fits ⟨z, hF⟩
  cases h with
  | @base k v κ p₀ e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have hsp' := hsp.setThr_right hn₁ hk₁ (κ b) (h', p.2)
    obtain ⟨z', hF'⟩ := hfit'
    obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
    have hsl : (σ₂.setThr s (κ b) (h', p.2)).slots = σ₂.slots := by
      rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 hsm₂)]
    have hsnd : g₁'.2 = g₁.2 := by
      have h1 := bigJoin_snd hside'
      rw [hsl] at h1
      exact h1.func ((bigJoin_snd hside).congr fun i _ =>
        (Cfg.part_snd_setThr (c' := κ b) (p' := (h', p.2)) hs₂ rfl g i).symm)
    have hnf : M.step ⟨k, v⟩ p.1 ≠ none :=
      (hsafe.unfold.base k v κ rfl emp p.1 (join_emp p.1)).1
    have hdv : Disjoint B (supp v) := hd.mono_right
      (supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k) (v := v)
        (Tree.supports_node_act hsafe.unfold.sup)))
    have hN : supp (𝔸 := 𝔸) b ∪ supp h' ⊆ supp z₀.1 ∪ supp (b, w') := by
      rw [supp_prod, hW _ _ _ hj']
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      tauto
    exact ⟨_, g₁', .quiet, σ₁, BStep.base hs₂ hnf hpe.1 hact hj' hdv hN, hside', .quiet hsnd, hsp'⟩
  | @fork P Qf κ p₀ pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have ha₁ : σ₁.pool.val a = none := FMap.not_mem_dom_iff.1 fun hm => hap (hsp.pool_sub_left hm)
    have ha₂ : a ∉ σ₂.pool.dom := fun hm => hap (hsp.pool_sub_right hm)
    have has : a ≠ s := fun e => ha₂ (e ▸ hsm₂)
    have hka₁ : σ₁.tok.val a = none := hsp.tok_left_none hz₀ haz
    have hka₂ : σ₂.tok.val a = none := hsp.tok_right_none hz₀ haz
    have hao₁ : σ₁.out.val a = none := FMap.not_mem_dom_iff.1 fun hm => hao (hsp.out_sub_left hm)
    have hsp' := (((hsp.setThr_right ha₁ hka₁ (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr_right
      hn₁ hk₁ (κ (Sum.inl a)) pp').setTok_right ha₁ hao₁ hka₁ Qf
    obtain ⟨z', hF'⟩ := hfit'
    obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
    -- the product of the second pool, without the run token of the child
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok a hside'
    rw [Cfg.tokPart_of (σ := ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a))
      pp').setTok a Qf) (FMap.val_insert_self _ _ _)] at hjr
    rw [Cfg.dropTok_setTok (σ := (σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s
      (κ (Sum.inl a)) pp') hka₂ Qf] at hr
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨fr, hfr, hppfr⟩ := join_assoc (join_comm hsplit) hpR
    obtain ⟨R', hR', hpR'⟩ := Cfg.take_thr hr (FMap.val_insert_self _ _ _)
    have hR'' := Cfg.setThr_others.1 hR'
    have hput : BigJoin ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).part g)
        ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).slots.erase (.thr s)) fr := by
      rw [Cfg.slots_setThr, Cfg.part_setThr,
        Finset.erase_insert_of_ne (fun e => has (Slot.thr.inj e))]
      exact BigJoin.put (fun hm => ha₂ (Cfg.thr_mem_slots.1 (Finset.mem_of_mem_erase hm))) hR hfr
    obtain rfl := hR''.func hput
    have hact' : TAct sem σ₁.toTbl g₁ (.fork a Qf) T' r := by
      rw [hsp.tbl]
      exact hact.frame hppfr hpR'
    refine ⟨_, g₁', .node (.fork a Qf), σ₁.withTbl T',
      BStep.fork hs₂ hP hpc hsplit ha₂ (fun hm => hao (hsp.out_sub_right hm)) hact, hside',
      .node (.fork a Qf hact' (join_comm hjr)) ?_, hsp'⟩
    exact Finset.disjoint_singleton_left.2 fun hm =>
      (Finset.mem_union.1 hm).elim (fun h => hap (hsp.pool_sub_left h))
        (fun h => hao (hsp.out_sub_left h))
  | @stop κ p₀ Qf ht htok hth hpQ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have htok₂ : σ₂.tok.val s = some Qf := (hsp.tok_right hsm₂).trans htok
    have hsp' := ((hsp.withTbl (σ.toTbl.thIns s (Qf, .stopped p))).dropThr_right hn₁).dropTok_right
      hk₁
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok s (Cfg.prod_dropThr.2 hR)
    rw [Cfg.tokPart_of (σ := σ₂.dropThr s) htok₂] at hjr
    obtain ⟨x, hx, hxr⟩ := join_assoc' hpR (join_comm hjr)
    have hth₁ : σ₁.th.val s = some (Qf, .running) := by rw [hsp.th_left]; exact hth
    have hact' : EAct sem σ₁.toTbl g₁ (.stop s p) (σ.toTbl.thIns s (Qf, .stopped p)) r := by
      refine .stop s Qf p hxr hth₁ ?_
      rw [hsp.tbl]
      exact .stop s Qf p hth hpQ hx
    exact ⟨_, r, .node (.stop s p), σ₁.withTbl _, BStep.stop hs₂ htok₂ hpQ, hr,
      .node hact' (Finset.disjoint_empty_left _), hsp'⟩
  | @stopRest κ p₀ r' Qf ht htok hpQ hth hr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have htok₂ : σ₂.tok.val s = some Qf := (hsp.tok_right hsm₂).trans htok
    obtain ⟨pr₂, hpr₂, hj⟩ := join_assoc' hr (join_comm hsp.rest)
    have hsp' := ((hsp.dropThr_right hn₁).setRest_right (join_comm hj)).dropTok_right hk₁
    have hside₀ : BigJoin (((σ₂.dropThr s).setRest pr₂).part g) ((σ₂.dropThr s).setRest pr₂).slots
        g₁ := by
      rw [Cfg.slots_setRest, Cfg.slots_dropThr, Cfg.part_setRest, Cfg.part_dropThr,
        Function.update_comm (by simp : Slot.thr s ≠ Slot.rest)]
      exact bigJoin_merge (i := Slot.thr s) (j := Slot.rest) (Cfg.thr_mem_slots.2 hsm₂)
        Cfg.rest_mem_slots (by simp) hside (by rw [Cfg.part_thr_of hs₂]; exact hpr₂)
    obtain ⟨r, hr', hjr⟩ := Cfg.bigJoin_dropTok s hside₀
    rw [Cfg.tokPart_of (σ := (σ₂.dropThr s).setRest pr₂) htok₂] at hjr
    exact ⟨_, r, .node (.stop s p), σ₁, BStep.stopRest hs₂ htok₂ hpQ hpr₂, hr',
      .node (.gone s Qf p (join_comm hjr) (by rw [hsp.th_left]; exact hth) hpQ)
        (Finset.disjoint_empty_left _), hsp'⟩
  | @ret x p₀ ht =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have hso : s ∉ σ.out.dom := fun hm =>
      Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hs) hm
    have ho₁ : σ₁.out.val s = none := FMap.not_mem_dom_iff.1 fun hm => hso (hsp.out_sub_left hm)
    have hsp' := (hsp.dropThr_right hn₁).putOut_right ho₁ hk₁ x p
    have hside' : BigJoin (((σ₂.dropThr s).putOut s x p).part g) ((σ₂.dropThr s).putOut s x p).slots
        g₁ := by
      rw [Cfg.slots_putOut, Cfg.slots_dropThr, Cfg.part_putOut, Cfg.part_dropThr]
      have h1 := BigJoin.move (k := Slot.out s) (Cfg.thr_mem_slots.2 hsm₂)
        (fun hm => hso (hsp.out_sub_right (Cfg.out_mem_slots.1 hm))) hside
      rwa [Cfg.part_thr_of hs₂] at h1
    exact ⟨_, g₁, .quiet, σ₁, BStep.ret hs₂, hside', .quiet rfl, hsp'⟩
  | @join a κ p₀ pq p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := proof_split_right_node hsp hside hs₂ NodeOf.join hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.join hact, hs', hm, hsp'⟩
  | @detach a κ p₀ p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := proof_split_right_node hsp hside hs₂ NodeOf.detach hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.detach hact, hs', hm, hsp'⟩
  | @newlock R κ p₀ r p' ℓ T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := proof_split_right_node hsp hside hs₂ NodeOf.newlock hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.newlock hact, hs', hm, hsp'⟩
  | @acquire ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := proof_split_right_node hsp hside hs₂ NodeOf.acquire hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.acquire hact, hs', hm, hsp'⟩
  | @release ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := proof_split_right_node hsp hside hs₂ NodeOf.release hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.release hact, hs', hm, hsp'⟩
  | @destroy ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := proof_split_right_node hsp hside hs₂ NodeOf.destroy hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.destroy hact, hs', hm, hsp'⟩

omit [Nominal 𝔸 X] in
theorem BStep.proof_merge (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {σ σ₁ σ₁' σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g g₁ g₁' z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (hb : BStep M sem σ₂ s B N l σ₂')
    (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁') (hmv : Move sem σ₁ g₁ l σ₁' g₁')
    (hfit₁ : Fits sem σ₁' g₁') (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hF : FitsAt sem σ g z) (hdz : Disjoint B (supp z.1)) :
    ∃ σ' N', Step M sem σ g s B N' σ' ∧ Split σ' σ₁' σ₂' ∧ N' ⊆ N ∪ supp z.1 := by
  cases hb with
  | @base k v κ p g₀ w _ _ b w' h' hs₂ hnf hjw hact hjw' hdv hN =>
    obtain ⟨rfl, -⟩ := hmv.quiet_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    have hsp' := hsp.setThr_right hn₁ hk₁ (κ b) (h', p.2)
    obtain ⟨z', hF₁'⟩ := hfit₁
    have hprod' := (hsp'.prod_iff hside').2 hF₁'.prod
    obtain ⟨e, he, hpe⟩ := Cfg.take_thr hF.prod hs
    obtain ⟨e', he', hpe'⟩ := Cfg.take_thr hprod' (FMap.val_insert_self _ _ _)
    obtain rfl := (Cfg.setThr_others.1 he').func he
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
    have hze : supp (𝔸 := 𝔸) z.1 = supp p.1 ∪ supp e'.1 := hW _ _ _ hpe.1
    have hze' : supp (𝔸 := 𝔸) z'.1 = supp h' ∪ supp e'.1 := hW _ _ _ hpe'.1
    have hBe : Disjoint B (supp e'.1) := hdz.mono_right (by rw [hze]; exact Finset.subset_union_right)
    obtain ⟨O₂, hO₂, hmem₂⟩ := (hM ⟨k, v⟩).move hnf hjw hO hmem hBsub
      (by rw [ActSig.supp_act]; exact hdv) hBw hjw' hpe.1 hpe'.1 hBe
    have hBsub' : B ⊆ supp (b, z'.1) := by
      intro a ha
      have h1 := hBsub ha
      have h2 : a ∉ supp w := Finset.disjoint_left.1 hBw ha
      rw [supp_prod, hW _ _ _ hjw'] at h1
      rw [hW _ _ _ hjw] at h2
      rw [supp_prod, hze']
      simp only [Finset.mem_union] at h1 h2 ⊢
      tauto
    refine ⟨_, _, Step.base hs he hpe ⟨O₂, hO₂, hmem₂, hBsub', hdz⟩ hpe'.1, hsp', ?_⟩
    rw [supp_prod, hze', hze]
    intro a ha
    have hN' := @hN a
    simp only [Finset.mem_union] at ha hN' ⊢
    tauto
  | @fork P Q κ p pc pp pp' a T₀ T₀' hs₂ hP hpc hsplit hap hao h₀ =>
    obtain ⟨T', hact, hnew, rfl⟩ := hmv.node_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    obtain ⟨z₁, hF₁'⟩ := hfit₁
    have haz : a ∉ z.2.2.2.dom := hact.fork_fresh (hsp.fitsAt_left hside hF) hF₁'.prod
    have hka₁ : σ₁.tok.val a = none := hsp.tok_left_none hF.prod haz
    cases hact with
    | node hl _ => exact hl.elim
    | fork _ _ hact₁ hj₁ =>
      obtain ⟨R, -, hpR⟩ := Cfg.take_thr hside hs₂
      have hsub : Sub pp g₁ := Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpR)
      have hact' : TAct sem σ.toTbl pp (.fork a Q) T' pp' := by
        rw [← hsp.tbl]
        exact h₀.restrict hact₁ hsub
      have hnew' : a ∉ σ₁.pool.dom ∪ σ₁.out.dom := Finset.disjoint_singleton_left.1 hnew
      rw [Finset.mem_union, not_or] at hnew'
      have ha : a ∉ σ.pool.dom := fun hm => (hsp.pool.mem_dom.1 hm).elim hnew'.1 hap
      have hao' : a ∉ σ.out.dom := fun hm => (hsp.out.mem_dom.1 hm).elim hnew'.2 hao
      have ha₁ : σ₁.pool.val a = none := FMap.not_mem_dom_iff.1 hnew'.1
      exact ⟨_, _, Step.fork hs hP hpc hsplit ha hao' hact' hF.prod haz,
        (((hsp.setThr_right ha₁ hka₁ _ _).withTbl T').setThr_right hn₁ hk₁ _ _).setTok_right
          ha₁ (FMap.not_mem_dom_iff.1 hnew'.2) hka₁ Q, Finset.subset_union_left⟩
  | @stop κ p Qf hs₂ htok₂ hpQ =>
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    have htok : σ.tok.val s = some Qf := hsp.tok.right htok₂
    -- the product of the second pool, before and after
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok s (Cfg.prod_dropThr.2 hR)
    rw [Cfg.tokPart_of (σ := σ₂.dropThr s) htok₂] at hjr
    have e := hside'.func hr
    subst e
    cases hact with
    | node hl _ => exact hl.elim
    | stop _ Q' _ hj₁ hth₁ hact₁ =>
      obtain ⟨Q'', hth'', -, -, hT⟩ := hact₁.stop_inv
      obtain rfl : Q' = Q'' := (Prod.mk.inj (Option.some.inj (hth₁.symm.trans hth''))).1
      obtain rfl : Q' = Qf := Excl.mk.inj (Option.some.inj
        ((runTok_sub ⟨_, hj₁⟩).symm.trans (Cfg.tok_whole hside htok₂)))
      have hth : σ.th.val s = some (Q', .running) := by rw [← hsp.th_left]; exact hth₁
      have hT' : σ.toTbl.thIns s (Q', .stopped p) = T' := by rw [hT, hsp.tbl]
      have hst : Step M sem σ g s ∅ ∅ (((σ.withTbl T').dropThr s).dropTok s) := by
        rw [← hT']
        exact Step.stop hs htok hth hpQ
      exact ⟨_, _, hst, ((hsp.withTbl T').dropThr_right hn₁).dropTok_right hk₁,
        Finset.empty_subset _⟩
    | gone _ Q' _ hj₁ hth₁ hq =>
      -- the table has no entry: then the part of the thread is the unit
      obtain rfl : Q' = Qf := Excl.mk.inj (Option.some.inj
        ((runTok_sub ⟨_, hj₁⟩).symm.trans (Cfg.tok_whole hside htok₂)))
      obtain rfl := join_func (join_comm hjr) hj₁
      obtain rfl : p = emp := join_cancel hpR (join_comm (join_emp _))
      have hth : σ.th.val s = none := by rw [← hsp.th_left]; exact hth₁
      exact ⟨_, _, Step.stopRest hs htok hpQ hth (join_comm (join_emp σ.rest)),
        ((hsp.dropThr_right hn₁).setRest_right hsp.rest).dropTok_right hk₁,
        Finset.empty_subset _⟩
  | @stopRest κ p r' Qf hs₂ htok₂ hpQ hpr₂ =>
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hsm₂ := FMap.mem_dom_of_eq_some hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ hsm₂)
    have htok : σ.tok.val s = some Qf := hsp.tok.right htok₂
    -- the product of the second pool, before and after
    have hside₀ : BigJoin (((σ₂.dropThr s).setRest r').part g) ((σ₂.dropThr s).setRest r').slots
        g₁ := by
      rw [Cfg.slots_setRest, Cfg.slots_dropThr, Cfg.part_setRest, Cfg.part_dropThr,
        Function.update_comm (by simp : Slot.thr s ≠ Slot.rest)]
      exact bigJoin_merge (i := Slot.thr s) (j := Slot.rest) (Cfg.thr_mem_slots.2 hsm₂)
        Cfg.rest_mem_slots (by simp) hside (by rw [Cfg.part_thr_of hs₂]; exact hpr₂)
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok s hside₀
    rw [Cfg.tokPart_of (σ := (σ₂.dropThr s).setRest r') htok₂] at hjr
    have e := hside'.func hr
    subst e
    cases hact with
    | node hl _ => exact hl.elim
    | gone _ Q' _ hj₁ hth₁ hq =>
      obtain ⟨r'', hr''⟩ := bigJoin_join (i := Slot.thr s) (j := Slot.rest)
        (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs)) Cfg.rest_mem_slots (by simp) hF.prod
      rw [Cfg.part_thr_of hs] at hr''
      obtain ⟨pr₂, hpr₂', hj⟩ := join_assoc' hr'' (join_comm hsp.rest)
      obtain rfl := join_func hpr₂ hpr₂'
      exact ⟨_, _, Step.stopRest hs htok hpQ (by rw [← hsp.th_left]; exact hth₁) hr'',
        ((hsp.dropThr_right hn₁).setRest_right (join_comm hj)).dropTok_right hk₁,
        Finset.empty_subset _⟩
    | stop _ Q' _ hj₁ hth₁ hact₁ =>
      -- the table has an entry: then the part of the thread is the unit
      obtain ⟨Q'', hth'', -, hjp, hT⟩ := hact₁.stop_inv
      obtain rfl : Q' = Q'' := (Prod.mk.inj (Option.some.inj (hth₁.symm.trans hth''))).1
      obtain rfl : Q' = Qf := Excl.mk.inj (Option.some.inj
        ((runTok_sub ⟨_, hj₁⟩).symm.trans (Cfg.tok_whole hside htok₂)))
      obtain rfl := join_cancel hj₁ (join_comm hjr)
      obtain rfl : p = emp := join_cancel hjp (join_comm (join_emp _))
      obtain rfl := join_func hpr₂ (join_comm (join_emp σ₂.rest))
      have hth : σ.th.val s = some (Q', .running) := by rw [← hsp.th_left]; exact hth₁
      have hT' : σ.toTbl.thIns s (Q', .stopped emp) = T' := by rw [hT, hsp.tbl]
      have hst : Step M sem σ g s ∅ ∅ (((σ.withTbl T').dropThr s).dropTok s) := by
        rw [← hT']
        exact Step.stop hs htok hth hpQ
      exact ⟨_, _, hst, ((hsp.withTbl T').dropThr_right hn₁).dropTok_right hk₁,
        Finset.empty_subset _⟩
  | @ret x p hs₂ =>
    obtain ⟨rfl, -⟩ := hmv.quiet_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    have ho₁ : σ₁'.out.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hs) (hsp.out_sub_left hm)
    exact ⟨_, _, Step.ret hs, (hsp.dropThr_right hn₁).putOut_right ho₁ hk₁ x p,
      Finset.empty_subset _⟩
  | @node c c' p p' l₀ _ _ T₀ T₀' hs₂ hn h₀ =>
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hs := hsp.pool.right hs₂
    have hn₁ := hsp.pool.left_none hs₂
    have hk₁ := hsp.tokL s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hs₂))
    obtain ⟨R, -, hpR⟩ := Cfg.take_thr hside hs₂
    have hact' : TAct sem σ.toTbl p l₀ T' p' := by
      rw [← hsp.tbl]
      exact h₀.restrict (hact.tact_of_plain hn.proof_plain) (Sub.of_join_left hpR)
    exact ⟨_, _, Step.proof_of_nodeOf hs hn hact', (hsp.withTbl T').setThr_right hn₁ hk₁ _ _,
      Finset.subset_union_left⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_split_env {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g' g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hmv : Move sem σ g l σ' g') (hfit' : Fits sem σ' g')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) :
    (∃ σ₁' g₁', Split σ' σ₁' σ₂ ∧ BigJoin (σ₂.part g') σ₂.slots g₁' ∧ Move sem σ₁ g₁ l σ₁' g₁' ∧
        ∀ l₀, l = .node l₀ → Disjoint l₀.new (σ₂.pool.dom ∪ σ₂.out.dom)) ∨
      ∃ s x r r', l = .cont s x r (σ₂.tok.val s) ∧ σ₂.out.val s = some (x, r) ∧
        Join r (σ₂.tokPart s) r' ∧ Join g r' g' ∧
        Split σ' σ₁ ((σ₂.dropOut s).dropTok s) ∧
        BigJoin (((σ₂.dropOut s).dropTok s).part g') ((σ₂.dropOut s).dropTok s).slots g₁ := by
  obtain ⟨z', hF'⟩ := hfit'
  cases l with
  | quiet =>
    obtain ⟨rfl, hq⟩ := hmv.quiet_inv
    obtain ⟨g₁', hside'⟩ := hsp.side_exists hF'.prod
    have hsnd : g₁'.2 = g₁.2 := (bigJoin_snd hside').func ((bigJoin_snd hside).congr fun i _ => by
      cases i with
      | env => exact hq.symm
      | _ => rfl)
    exact Or.inl ⟨σ₁, g₁', hsp, hside', .quiet hsnd, fun l₀ e => by cases e⟩
  | node l₀ =>
    obtain ⟨T', hact, hn, rfl⟩ := hmv.node_inv
    have hsp' := hsp.withTbl T'
    obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hside
    obtain ⟨R', hR', hgR'⟩ := Cfg.take_env hside'
    obtain rfl := (Cfg.env_others (g' := g) hR').func hR
    have hact' : EAct sem σ₁.toTbl g₁ l₀ T' g₁' := by
      rw [hsp.tbl]
      exact hact.frame hgR hgR'
    refine Or.inl ⟨σ₁.withTbl T', g₁', hsp', hside',
      .node hact' (hn.mono_right (Finset.union_subset_union hsp.pool_sub_left hsp.out_sub_left)),
      fun l₁ e => ?_⟩
    cases e
    exact hn.mono_right (Finset.union_subset_union hsp.pool_sub_right hsp.out_sub_right)
  | cont s x r o =>
    obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := hmv.cont_inv
    rcases hsp.out.cases ho with ⟨ho₁, ho₂⟩ | ⟨ho₂, ho₁⟩
    · have hsm₁ : s ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some ho₁
      have hsp' := (hsp.dropOut_left ho₂).dropTok_left
        (hsp.tokR s (Finset.mem_union_right _ hsm₁))
      obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
      obtain ⟨R, hR, hgR⟩ := Cfg.take_env hside
      obtain ⟨R', hR', hgR'⟩ := Cfg.take_env hside'
      obtain rfl := (Cfg.env_others (g' := g) hR').func hR
      obtain ⟨gR, hgR₂, hj₁⟩ := join_xchg hj hgR'
      obtain rfl := join_func hgR hgR₂
      have hr₁ : Join r (σ₁.tokPart s) r' := by rw [hsp.tokPart_left_out hsm₁]; exact hr
      have hm := Move.cont (sem := sem) ho₁ hr₁ hj₁
      rw [hsp.tok_left_out hsm₁] at hm
      exact Or.inl ⟨(σ₁.dropOut s).dropTok s, g₁', hsp', hside', hm, fun l₀ e => by cases e⟩
    · have hsm₂ : s ∈ σ₂.out.dom := FMap.mem_dom_of_eq_some ho₂
      have hr₂ : Join r (σ₂.tokPart s) r' := by rw [hsp.tokPart_right_out hsm₂]; exact hr
      exact Or.inr ⟨s, x, r, r', by rw [hsp.tok_right_out hsm₂], ho₂, hr₂, hj,
        (hsp.dropOut_right ho₁).dropTok_right (hsp.tokL s (Finset.mem_union_right _ hsm₂)),
        Cfg.bigJoin_cont hside ho₂ hr₂ hj⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_merge_env {σ σ₁ σ₁' σ₂ : Cfg 𝔸 S W Fml X} {g g' g₁ g₁' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hmv : Move sem σ₁ g₁ l σ₁' g₁') (hok : MvOk sem g l g')
    (hnew : ∀ l₀, l = .node l₀ → Disjoint l₀.new (σ₂.pool.dom ∪ σ₂.out.dom))
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hside' : BigJoin (σ₂.part g') σ₂.slots g₁') :
    ∃ σ', Move sem σ g l σ' g' ∧ Split σ' σ₁' σ₂ := by
  cases l with
  | quiet =>
    obtain ⟨rfl, -⟩ := hmv.quiet_inv
    exact ⟨σ, .quiet hok, hsp⟩
  | node l₀ =>
    obtain ⟨T', hact, hn, rfl⟩ := hmv.node_inv
    obtain ⟨T₀, T₀', h₀⟩ := hok
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hside
    obtain ⟨R', hR', hgR'⟩ := Cfg.take_env hside'
    obtain rfl := (Cfg.env_others (g' := g) hR').func hR
    have hact' : EAct sem σ.toTbl g l₀ T' g' := by
      rw [← hsp.tbl]
      exact h₀.restrict hact hgR hgR'
    refine ⟨σ.withTbl T', .node hact' ?_, hsp.withTbl T'⟩
    refine Finset.disjoint_left.2 fun a ha hm => ?_
    rcases Finset.mem_union.1 hm with hm | hm
    · rcases hsp.pool.mem_dom.1 hm with h | h
      · exact Finset.disjoint_left.1 hn ha (Finset.mem_union_left _ h)
      · exact Finset.disjoint_left.1 (hnew l₀ rfl) ha (Finset.mem_union_left _ h)
    · rcases hsp.out.mem_dom.1 hm with h | h
      · exact Finset.disjoint_left.1 hn ha (Finset.mem_union_right _ h)
      · exact Finset.disjoint_left.1 (hnew l₀ rfl) ha (Finset.mem_union_right _ h)
  | cont s x r o =>
    obtain ⟨ho₁, rfl, -, rfl⟩ := hmv.cont_inv
    have hsm₁ : s ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some ho₁
    rw [hsp.tok_left_out hsm₁] at hok ⊢
    obtain ⟨p', h1, h2⟩ := hok
    exact ⟨(σ.dropOut s).dropTok s, .cont (hsp.out.left ho₁) h1 h2,
      (hsp.dropOut_left (hsp.out.right_none ho₁)).dropTok_left
        (hsp.tokR s (Finset.mem_union_right _ hsm₁))⟩

section Sims

variable {E : Env 𝔸 W Fml X}

theorem proof_split_sim (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Good M sem u.1 u.2.1 (E.part u.2.2)) where
  step := by
    rintro _ _ u' ⟨hJ, hD, hG⟩ hstep
    cases hJ with
    | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
      obtain rfl : D = D₁ := hD
      have hG' := EStep.good hstep hG
      cases hstep with
      | @mk _ _ σ' _ s B N z hF hs hd =>
        have hF₁ := hsp.fitsAt_left hside hF
        have hfit' : Fits sem σ' (E.part q) := hs.fits ⟨z, hF⟩
        obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hs.mem_pool
        rcases hsp.pool.cases hsc with ⟨hs₁, -⟩ | ⟨hs₂, -⟩
        · obtain ⟨σ₁', hs', hsp'⟩ := hs.proof_split_left hsp hside hF hs₁
          exact ⟨(_, σ₁', (σ₂, g₁, q)),
            Or.inl (EStep.mk
              (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
              (q := (σ₂, g₁, q)) hF₁ hs' hd),
            JRel.mk hsp' hside hfit' (Finset.Subset.refl _)
              (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)), rfl, hG'⟩
        · obtain ⟨σ₂', g₁', l, σ₁', hb, hside', hmv, hsp'⟩ :=
            hs.proof_split_right hW hsp hside hF (hG.safe s c p hsc)
              (hd.mono_right Finset.subset_union_left) hs₂
          obtain ⟨z', hF'⟩ := hfit'
          refine ⟨(_, σ₁', (σ₂', g₁', q)),
            Or.inr (EMove.mk
              (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
              (q := (σ₂, g₁, q)) (q' := (σ₂', g₁', q)) hF₁ (BsThr.mk hb hside') hmv
              ⟨z', hsp'.fitsAt_left hside' hF'⟩ hd),
            JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) ?_, rfl, hG'⟩
          intro a ha
          have h1 := hb.proof_ids ha
          have h2 := @hids a
          simp only [Finset.mem_union] at h1 h2 ⊢
          tauto
  move := by
    rintro _ _ acc u' ⟨hJ, hD, hG⟩ hmove
    cases hJ with
    | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
      obtain rfl : D = D₁ := hD
      have hG' := EMove.good hmove hG
      cases hmove with
      | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit' hd =>
        have hF₁ := hsp.fitsAt_left hside hF
        have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D ∪ N ∪ supp z.1 :=
          hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        rcases hmv.proof_split_env hfit' hsp hside with
          ⟨σ₁', g₁', hsp', hside', hmv₁, hnew⟩ | ⟨s, x, r, r', rfl, ho₂, hr, hj, hsp', hside'⟩
        · obtain ⟨z', hF'⟩ := hfit'
          exact ⟨acc, (_, σ₁', (σ₂, g₁', q')),
            EMove.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
              (q := (σ₂, g₁, q)) (q' := (σ₂, g₁', q')) hF₁ (BsEnv.env hmE hnew hmv.ok hside')
              hmv₁ ⟨z', hsp'.fitsAt_left hside' hF'⟩ hd,
            fun h => h, JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids', rfl, hG'⟩
        · refine ⟨acc, (_, σ₁, ((σ₂.dropOut s).dropTok s, g₁, q')),
            EMove.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
              (q := (σ₂, g₁, q)) (q' := ((σ₂.dropOut s).dropTok s, g₁, q')) hF₁
              (BsEnv.take hmE ho₂ hr hj hside')
              (Move.quiet rfl) ⟨z, hF₁⟩ hd,
            fun h => h, JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) ?_, rfl, hG'⟩
          exact (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
            hids'
  bot := by
    rintro _ _ ⟨hJ, -, -⟩ hb
    cases hJ with
    | mk hsp _ _ _ _ => exact hsp.atBot_iff.1 hb

omit [Nominal 𝔸 X] in
theorem proof_merge_sim (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) :
    Sys.Sim (W3 M sem E).joined (sys M sem E) (fun v u => JRel sem E u v) where
  step := by
    rintro _ _ v' hJ hstep
    cases hJ with
    | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
      obtain ⟨z₀, hF₀⟩ := hfit
      rcases hstep with ha | hb
      · cases ha with
        | @mk _ _ σ₁' _ s B N z hF₁ hs hd =>
          have hF₁' : FitsAt sem σ₁ g₁ z := hF₁
          have hs₀ : Step M sem σ₁ g₁ s B N σ₁' := hs
          have hF : FitsAt sem σ (E.part q) z := hsp.fitsAt_of_left hside hF₀.out hF₁'
          obtain ⟨σ', hs', hsp'⟩ := hs₀.proof_merge_left hsp hside hF
            (hd.mono_right (hids.trans Finset.subset_union_left))
          refine ⟨(D ∪ N ∪ supp z.1, σ', q),
            EStep.mk hF hs' (hd.mono_right (Finset.union_subset_union_left hsub)),
            JRel.mk hsp' hside (hs'.fits ⟨z, hF⟩)
              (Finset.union_subset_union_left (Finset.union_subset_union_left hsub))
              (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left))⟩
      · cases hb with
        | @mk _ _ σ₁' _ q₁' B N l z hF₁ hm hmv hfit₁ hd =>
          have hF₁' : FitsAt sem σ₁ g₁ z := hF₁
          have hF : FitsAt sem σ (E.part q) z := hsp.fitsAt_of_left hside hF₀.out hF₁'
          cases hm with
          | @mk _ σ₂' _ g₁' _ s _ _ _ hbs hside' =>
            have hmv₀ : Move sem σ₁ g₁ l σ₁' g₁' := hmv
            have hfit₀ : Fits sem σ₁' g₁' := hfit₁
            obtain ⟨σ', N', hs', hsp', hN'⟩ := hbs.proof_merge hW hM hside' hmv₀ hfit₀ hsp hside hF
              (hd.mono_right Finset.subset_union_right)
            refine ⟨(D ∪ N' ∪ supp z.1, σ', q),
              EStep.mk hF hs' (hd.mono_right (Finset.union_subset_union_left hsub)),
              JRel.mk hsp' hside' (hs'.fits ⟨z, hF⟩) ?_ ?_⟩
            · intro a ha
              have h1 := @hsub a
              have h2 := @hN' a
              simp only [Finset.mem_union] at ha h2 ⊢
              tauto
            · intro a ha
              have h1 := hbs.proof_ids ha
              have h2 := @hids a
              simp only [Finset.mem_union] at h1 h2 ⊢
              tauto
  move := by
    rintro _ _ acc v' hJ hmove
    cases hJ with
    | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
      obtain ⟨z₀, hF₀⟩ := hfit
      cases hmove with
      | @mk _ _ σ₁' _ q₁' B N l z hF₁ hm hmv hfit₁ hd =>
        have hF₁' : FitsAt sem σ₁ g₁ z := hF₁
        have hF : FitsAt sem σ (E.part q) z := hsp.fitsAt_of_left hside hF₀.out hF₁'
        have hd' : Disjoint B (D ∪ supp z.1) :=
          hd.mono_right (Finset.union_subset_union_left hsub)
        have hsub' : D ∪ N ∪ supp z.1 ⊆ D₁ ∪ N ∪ supp z.1 :=
          Finset.union_subset_union_left (Finset.union_subset_union_left hsub)
        have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ ∪ N ∪ supp z.1 :=
          hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hm' : BsEnv sem E (σ₂, g₁, q) B N l acc q₁' := hm
        cases hm' with
        | @env _ _ g₁' _ q' _ _ _ _ hmE hnew hok hside' =>
          have hmv₀ : Move sem σ₁ g₁ l σ₁' g₁' := hmv
          obtain ⟨σ', hmv', hsp'⟩ := hmv₀.proof_merge_env hok hnew hsp hside hside'
          obtain ⟨z', hF₁''⟩ := hfit₁
          have hF₁''' : FitsAt sem σ₁' g₁' z' := hF₁''
          have hF' := hsp'.fitsAt_of_left hside' (hmv'.proof_out_disj hF₀.out) hF₁'''
          exact ⟨acc, (_, σ', q'), EMove.mk hF hmE hmv' ⟨z', hF'⟩ hd', fun h => h,
            JRel.mk hsp' hside' ⟨z', hF'⟩ hsub' hids'⟩
        | @take _ _ _ q' _ _ _ s x r r' hmE ho₂ hr hj hside' =>
          have hmv₀ : Move sem σ₁ g₁ .quiet σ₁' g₁ := hmv
          obtain ⟨rfl, -⟩ := hmv₀.quiet_inv
          have hsm₂ : s ∈ σ₂.out.dom := FMap.mem_dom_of_eq_some ho₂
          have hsp' := (hsp.dropOut_right (hsp.out.left_none ho₂)).dropTok_right
            (hsp.tokL s (Finset.mem_union_right _ hsm₂))
          rw [hsp.tok_right_out hsm₂] at hmE
          rw [hsp.tokPart_right_out hsm₂] at hr
          obtain ⟨z', hF₁''⟩ := hfit₁
          have hF₁''' : FitsAt sem σ₁' g₁ z' := hF₁''
          have hF' := hsp'.fitsAt_of_left hside'
            (hF₀.out.mono_right (Finset.erase_subset _ _)) hF₁'''
          refine ⟨acc, (_, (σ.dropOut s).dropTok s, q'),
            EMove.mk hF hmE (Move.cont (hsp.out.right ho₂) hr hj) ⟨z', hF'⟩ hd', fun h => h,
            JRel.mk hsp' hside' ⟨z', hF'⟩ hsub' ?_⟩
          exact (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
            hids'
  bot := by
    rintro _ _ hJ hb
    cases hJ with
    | mk hsp _ _ _ _ => exact hsp.atBot_iff.2 hb

end Sims

end Pool

end SSA
