module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyProph.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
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
    exact PrAt.of_keeps hb hw hs h'
  · obtain ⟨y₀, hbd, hm, -⟩ := h
    obtain ⟨hb, hw, hs⟩ := proof_rest_move_keeps hm hl
    exact PrAt.of_bd hbd hq (PrAt.of_keeps hb hw hs h')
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
    have hss := LzBd.wait_ssub hbd
    show (∀ c ∈ x'.bound, c.1 ∉ x'.wait ∧ c.2 ∉ x'.wait) ∧ x'.wait ⊆ x.wait ∧
      (x'.bound ≠ x.bound → x'.wait ⊂ x.wait)
    rw [hb, hw]
    exact ⟨LzBd.made_keeps hbd hq, hss.subset, fun _ => hss⟩
  · obtain ⟨rfl, -⟩ := h
    exact ⟨hq, subset_rfl, fun h => absurd rfl h⟩
  · exact h.elim

theorem proof_bk_tr_cases {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr v v') (hout : v.1.2.1.out = FMap.empty) :
    v'.1.2.2 = v.1.2.2 ∨ ∃ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z) (acc : Bool),
      (Env.lazyOf M sem E G Rs F).move v.1.2.2 B N l acc v'.1.2.2 ∧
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
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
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

end

end SSA.Ve2a996fe.SC.Pool
