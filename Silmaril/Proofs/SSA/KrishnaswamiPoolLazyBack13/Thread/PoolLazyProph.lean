module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyProph.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
theorem LzSt.proof_mem_bind_wait {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q}
    {w u a : 𝔸} : a ∈ (x.bind w u).wait ↔ a ≠ u ∧ FinPerm.swap w u a ∈ x.wait := by
  show a ∈ (x.wait.map (FinPerm.swap w u).toEmbedding).erase u ↔ _
  rw [Finset.mem_erase, FinPerm.mem_map, FinPerm.swap_inv]

theorem LzSt.proof_fresh_of_supp {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {u : 𝔸}
    (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) :
    u ∉ x.wait ∧ u ∉ x.seen ∧ ∀ c ∈ x.bound, c.1 ≠ u ∧ c.2 ≠ u := by
  obtain ⟨s₀, hs, hu⟩ := hu
  obtain ⟨-, -, -, h4, -, h6, h7, -⟩ := LzSt.supports_iff.1 hs
  exact ⟨fun h => hu (h4 h), fun h => hu (h7 h), fun c hc =>
    ⟨fun e => hu (e ▸ (h6 c hc).1), fun e => hu (e ▸ (h6 c hc).2)⟩⟩

theorem LzSt.proof_bind_bound {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {w u : 𝔸}
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀)
    (h : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait) : (x.bind w u).bound = (w, u) :: x.bound := by
  obtain ⟨-, -, hb⟩ := LzSt.proof_fresh_of_supp hu
  show (w, u) :: x.bound.map _ = _
  congr 1
  conv_rhs => rw [← List.map_id x.bound]
  refine List.map_congr_left fun c hc => ?_
  have h1 : c.1 ≠ w := fun e => (h c hc).1 (e ▸ hw)
  have h2 : c.2 ≠ w := fun e => (h c hc).2 (e ▸ hw)
  rw [FinPerm.swap_apply_of_ne_of_ne h1 (hb c hc).1, FinPerm.swap_apply_of_ne_of_ne h2 (hb c hc).2]
  rfl

theorem LzSt.proof_bind_wait_ssub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q}
    {w u : 𝔸} (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) :
    (x.bind w u).wait ⊂ x.wait ∧ w ∉ (x.bind w u).wait := by
  obtain ⟨huw, -, -⟩ := LzSt.proof_fresh_of_supp hu
  have hwu : w ≠ u := fun e => huw (e ▸ hw)
  have hsub : (x.bind w u).wait ⊆ x.wait := by
    intro a ha
    obtain ⟨hau, ha⟩ := LzSt.proof_mem_bind_wait.1 ha
    by_cases haw : a = w
    · exact haw ▸ hw
    · rwa [FinPerm.swap_apply_of_ne_of_ne haw hau] at ha
  have hnw : w ∉ (x.bind w u).wait := by
    rw [LzSt.proof_mem_bind_wait, FinPerm.swap_apply_left]
    exact fun h => huw h.2
  exact ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hnw (e ▸ hw)⟩, hnw⟩

theorem LzSt.proof_bind_made {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {w u : 𝔸}
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀)
    (h : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait) :
    ∀ c ∈ (x.bind w u).bound, c.1 ∉ (x.bind w u).wait ∧ c.2 ∉ (x.bind w u).wait := by
  have hsub := (LzSt.proof_bind_wait_ssub hw hu).1.subset
  have hnw := (LzSt.proof_bind_wait_ssub hw hu).2
  rw [LzSt.proof_bind_bound hw hu h]
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨hnw, fun h' => (LzSt.proof_mem_bind_wait.1 h').1 rfl⟩
  · exact ⟨fun h' => (h c hc).1 (hsub h'), fun h' => (h c hc).2 (hsub h')⟩

theorem LzBd.proof_made_keeps {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) (hx : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait) :
    ∀ c ∈ y.bound, c.1 ∉ y.wait ∧ c.2 ∉ y.wait := by
  induction h with
  | one hw _ hu _ => exact LzSt.proof_bind_made hw hu hx
  | more _ hw _ hu ih => exact LzSt.proof_bind_made hw hu ih

theorem PrAt.proof_unbind {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {w u : 𝔸}
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀)
    (hx : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait) (h : PrAt bs (x.bind w u)) : PrAt bs x := by
  obtain ⟨pre, hbs, hP⟩ := h
  obtain ⟨huw, hus, hub⟩ := LzSt.proof_fresh_of_supp hu
  have hB := LzSt.proof_bind_bound hw hu hx
  have hsub := (LzSt.proof_bind_wait_ssub hw hu).1.subset
  rw [hB] at hbs
  have hap : ∀ b ∈ pre, b.2 ≠ w ∧ b.2 ≠ u := fun b hb =>
    hP.apart b hb (w, u) (hB ▸ List.mem_cons_self ..)
  refine ⟨pre ++ [(w, u)], by rw [hbs, List.append_assoc]; rfl, ?_, ?_, ?_, ?_, hx⟩
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hsub (hP.wait b hb)
    · rw [List.mem_singleton.1 hb]; exact hw
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · intro hs
      refine hP.seen b hb ?_
      show b.2 ∈ x.seen.map (FinPerm.swap w u).toEmbedding
      rw [FinPerm.mem_map, FinPerm.swap_inv,
        FinPerm.swap_apply_of_ne_of_ne (hap b hb).1 (hap b hb).2]
      exact hs
    · rw [List.mem_singleton.1 hb]; exact hus
  · rw [List.map_append, List.nodup_append]
    refine ⟨hP.nodup, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    rw [List.map_singleton, List.mem_singleton] at hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact hb ▸ (hap c hc).2
  · intro b hb c hc
    rcases List.mem_append.1 hb with hb | hb
    · exact hP.apart b hb c (hB ▸ List.mem_cons_of_mem _ hc)
    · rw [List.mem_singleton.1 hb]
      exact ⟨(hub c hc).1.symm, (hub c hc).2.symm⟩

theorem PrAt.proof_of_bd {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) (hx : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait)
    (hy : PrAt bs y) : PrAt bs x := by
  induction h with
  | one hw _ hu _ => exact PrAt.proof_unbind hw hu hx hy
  | more h' hw _ hu ih => exact ih (PrAt.proof_unbind hw hu (LzBd.proof_made_keeps h' hx) hy)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem PrAt.proof_of_keeps {Q : Type u} {x x' : LzSt 𝔸 S W Fml Y Q} (hb : x'.bound = x.bound)
    (hw : x'.wait = x.wait) (hs : x.seen ⊆ x'.seen) (h : PrAt bs x') : PrAt bs x := by
  obtain ⟨pre, hbs, hP⟩ := h
  refine ⟨pre, hb ▸ hbs, fun b h => hw ▸ hP.wait b h, fun b h h' => hP.seen b h (hs h'),
    hP.nodup, fun b h c hc => hP.apart b h c (hb ▸ hc), fun c hc => ?_⟩
  rw [← hw]
  exact hP.made c (hb ▸ hc)

theorem LzBd.proof_wait_ssub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) : y.wait ⊂ x.wait := by
  induction h with
  | one hw _ hu _ => exact (LzSt.proof_bind_wait_ssub hw hu).1
  | more _ hw _ hu ih => exact (LzSt.proof_bind_wait_ssub hw hu).1.trans ih

theorem proof_rest_move_keeps {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {x x' : LzSt 𝔸 S W Fml Y E.Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (h : (Env.rest M sem E G hid Rs F).move x B N l acc x')
    (hl : ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o) :
    x'.bound = x.bound ∧ x'.wait = x.wait ∧ x.seen ⊆ x'.seen := by
  obtain ⟨hm, -, -⟩ := h
  rcases hm with ⟨hT, -, -⟩ | ⟨hP, -⟩ | ⟨l₀, -, -, -, hw, -, hb, hs, -⟩
  · cases hT with
    | out => exact ⟨rfl, rfl, fun a ha => by simp [ha]⟩
    | own => exact ⟨rfl, rfl, fun a ha => by simp [ha]⟩
    | resume => exact absurd rfl (hl _ _ _ _)
  · cases hP with
    | rel => exact ⟨rfl, rfl, fun a ha => by simp [ha]⟩
    | stop => exact ⟨rfl, rfl, fun a ha => by simp [ha]⟩
  · exact ⟨hb, hw, hs ▸ fun a ha => by simp [ha]⟩

theorem PrAt.proof_of_move {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {q q' : (Env.lazy M sem E G hid Rs F).Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (h : (Env.lazy M sem E G hid Rs F).move q B N l acc q')
    (hl : ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o)
    (hq : ∀ c ∈ (lzOf q).bound, c.1 ∉ (lzOf q).wait ∧ c.2 ∉ (lzOf q).wait)
    (h' : PrAt bs (lzOf q')) : PrAt bs (lzOf q) := by
  rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
  · obtain ⟨hb, hw, hs⟩ := proof_rest_move_keeps h hl
    exact PrAt.proof_of_keeps hb hw hs h'
  · obtain ⟨y₀, hbd, hm, -⟩ := h
    obtain ⟨hb, hw, hs⟩ := proof_rest_move_keeps hm hl
    exact PrAt.proof_of_bd hbd hq (PrAt.proof_of_keeps hb hw hs h')
  · obtain ⟨rfl, -⟩ := h
    exact h'
  · exact h.elim

theorem proof_lazy_move_made {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {q q' : (Env.lazy M sem E G hid Rs F).Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (h : (Env.lazy M sem E G hid Rs F).move q B N l acc q')
    (hl : ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o)
    (hq : ∀ c ∈ (lzOf q).bound, c.1 ∉ (lzOf q).wait ∧ c.2 ∉ (lzOf q).wait) :
    (∀ c ∈ (lzOf q').bound, c.1 ∉ (lzOf q').wait ∧ c.2 ∉ (lzOf q').wait) ∧
      (lzOf q').wait ⊆ (lzOf q).wait ∧
      ((lzOf q').bound ≠ (lzOf q).bound → (lzOf q').wait ⊂ (lzOf q).wait) := by
  rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
  · obtain ⟨hb, hw, -⟩ := proof_rest_move_keeps h hl
    show (∀ c ∈ x'.bound, c.1 ∉ x'.wait ∧ c.2 ∉ x'.wait) ∧ x'.wait ⊆ x.wait ∧
      (x'.bound ≠ x.bound → x'.wait ⊂ x.wait)
    rw [hb, hw]
    exact ⟨hq, subset_rfl, fun h => absurd rfl h⟩
  · obtain ⟨y₀, hbd, hm, -⟩ := h
    obtain ⟨hb, hw, -⟩ := proof_rest_move_keeps hm hl
    have hss := LzBd.proof_wait_ssub hbd
    show (∀ c ∈ x'.bound, c.1 ∉ x'.wait ∧ c.2 ∉ x'.wait) ∧ x'.wait ⊆ x.wait ∧
      (x'.bound ≠ x.bound → x'.wait ⊂ x.wait)
    rw [hb, hw]
    exact ⟨LzBd.proof_made_keeps hbd hq, hss.subset, fun _ => hss⟩
  · obtain ⟨rfl, -⟩ := h
    exact ⟨hq, subset_rfl, fun h => absurd rfl h⟩
  · exact h.elim

theorem proof_bk_tr_cases {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : (bkSys M sem (Env.lazyOf M sem E G Rs)).tr v v') (hout : v.1.2.1.out = FMap.empty) :
    v'.1.2.2 = v.1.2.2 ∨ ∃ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z) (acc : Bool),
      (Env.lazyOf M sem E G Rs).move v.1.2.2 B N l acc v'.1.2.2 ∧
      ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o := by
  obtain ⟨⟨D, σ, q⟩, gh⟩ := v
  obtain ⟨⟨D', σ', q'⟩, gh'⟩ := v'
  rcases htr with hs | ⟨b, hm, -⟩
  · left
    cases hs
    rfl
  · right
    cases hm with
    | mk _ hmv hMove _ _ =>
      refine ⟨_, _, _, b, hmv, fun t z r o he => ?_⟩
      subst he
      cases hMove with
      | cont h _ _ =>
        have hout' : σ.out = FMap.empty := hout
        rw [hout'] at h
        simp [FMap.empty] at h

theorem proof_prAt_of_seq
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty)
    (h0 : ∀ c ∈ (lzOf (f 0).1.2.2).bound,
      c.1 ∉ (lzOf (f 0).1.2.2).wait ∧ c.2 ∉ (lzOf (f 0).1.2.2).wait) :
    ∃ bs : List (𝔸 × 𝔸), ∀ i, PrAt bs (lzOf (f i).1.2.2) := by
  classical
  have hT := fun i => proof_bk_tr_cases (htr i) (hout i)
  have hmade : ∀ i, ∀ c ∈ (lzOf (f i).1.2.2).bound,
      c.1 ∉ (lzOf (f i).1.2.2).wait ∧ c.2 ∉ (lzOf (f i).1.2.2).wait := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      rcases hT i with he | ⟨B, N, l, acc, hm, hl⟩
      · rw [he]; exact ih
      · exact (proof_lazy_move_made hm hl ih).1
  have hsub : ∀ i, (lzOf (f (i + 1)).1.2.2).wait ⊆ (lzOf (f i).1.2.2).wait ∧
      ((lzOf (f (i + 1)).1.2.2).bound ≠ (lzOf (f i).1.2.2).bound →
        (lzOf (f (i + 1)).1.2.2).wait ⊂ (lzOf (f i).1.2.2).wait) := by
    intro i
    rcases hT i with he | ⟨B, N, l, acc, hm, hl⟩
    · rw [he]; exact ⟨subset_rfl, fun h => absurd rfl h⟩
    · exact (proof_lazy_move_made hm hl (hmade i)).2
  have hback : ∀ i bs, PrAt bs (lzOf (f (i + 1)).1.2.2) → PrAt bs (lzOf (f i).1.2.2) := by
    intro i bs h
    rcases hT i with he | ⟨B, N, l, acc, hm, hl⟩
    · rwa [he] at h
    · exact PrAt.proof_of_move hm hl (hmade i) h
  -- the number of the stand-ins is antitone: it is constant from some index on
  have hanti : Antitone fun i => (lzOf (f i).1.2.2).wait.card :=
    antitone_nat_of_succ_le fun i => Finset.card_le_card (hsub i).1
  have hex : ∃ n, ∃ i, (lzOf (f i).1.2.2).wait.card = n := ⟨_, 0, rfl⟩
  obtain ⟨I, hI⟩ := Nat.find_spec hex
  have hc : ∀ k, (lzOf (f (I + k)).1.2.2).wait.card = Nat.find hex := fun k =>
    le_antisymm (hI ▸ hanti (Nat.le_add_right I k)) (Nat.find_min' hex ⟨_, rfl⟩)
  have hbI : ∀ k, (lzOf (f (I + k)).1.2.2).bound = (lzOf (f I).1.2.2).bound := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      by_contra hne
      have hlt := Finset.card_lt_card ((hsub (I + k)).2 (fun e => hne (e.trans ih)))
      have h1 : (lzOf (f (I + k + 1)).1.2.2).wait.card = Nat.find hex := hc (k + 1)
      rw [h1, hc k] at hlt
      exact lt_irrefl _ hlt
  refine ⟨(lzOf (f I).1.2.2).bound, fun i => ?_⟩
  have hge : ∀ k, PrAt (lzOf (f I).1.2.2).bound (lzOf (f (I + k)).1.2.2) := fun k =>
    ⟨[], by rw [List.nil_append]; exact (hbI k).symm, ⟨by simp, by simp, List.nodup_nil, by simp, hmade _⟩⟩
  have hdown : ∀ k j, PrAt (lzOf (f I).1.2.2).bound (lzOf (f (j + k)).1.2.2) →
      PrAt (lzOf (f I).1.2.2).bound (lzOf (f j).1.2.2) := by
    intro k
    induction k with
    | zero => exact fun j h => h
    | succ k ih => exact fun j h => ih j (hback (j + k) _ (by rwa [← Nat.add_assoc] at h))
  exact hdown I i (by rw [Nat.add_comm]; exact hge i)

end SSA.V35c1ddb8.SC.Pool
