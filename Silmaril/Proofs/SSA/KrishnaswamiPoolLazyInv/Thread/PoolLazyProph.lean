module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackLem.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyProph.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyProph.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

open _root_.SSA.V35c1ddb8.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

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
      · exact (lazy_move_made hm hl ih).1
  have hsub : ∀ i, (lzOf (f (i + 1)).1.2.2).wait ⊆ (lzOf (f i).1.2.2).wait ∧
      ((lzOf (f (i + 1)).1.2.2).bound ≠ (lzOf (f i).1.2.2).bound →
        (lzOf (f (i + 1)).1.2.2).wait ⊂ (lzOf (f i).1.2.2).wait) := by
    intro i
    rcases hT i with he | ⟨B, N, l, acc, hm, hl⟩
    · rw [he]; exact ⟨subset_rfl, fun h => absurd rfl h⟩
    · exact (lazy_move_made hm hl (hmade i)).2
  have hback : ∀ i bs, PrAt bs (lzOf (f (i + 1)).1.2.2) → PrAt bs (lzOf (f i).1.2.2) := by
    intro i bs h
    rcases hT i with he | ⟨B, N, l, acc, hm, hl⟩
    · rwa [he] at h
    · exact PrAt.of_move hm hl (hmade i) h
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

end SSA.V4648594c.SC.Pool
