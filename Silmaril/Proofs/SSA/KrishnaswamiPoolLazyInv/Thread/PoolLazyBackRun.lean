module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.KrishnaswamiUnifPrefix.Run.SysSeqReach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackRun.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
private theorem bk_tr_step {M : Machine 𝔸 S W} {L : SSA.Pool.Env 𝔸 W Fml Z}
    (v s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) (gh : BkGh 𝔸) (h : (sys M sem L).tr v s') :
    ∃ gh', (bkSys M sem L).tr (v, gh) (s', gh') ∧
      ((sys M sem L).move v true s' → (bkSys M sem L).move (v, gh) true (s', gh')) := by
  by_cases hm : ∃ acc, (sys M sem L).move v acc s'
  · obtain ⟨acc, hm⟩ := hm
    exact ⟨gh, Or.inr ⟨acc, hm, rfl⟩, fun h' => ⟨h', rfl⟩⟩
  · rcases h with hs | hm'
    · obtain ⟨D, σ, q⟩ := v
      cases hs with
      | mk hf hst hd =>
        exact ⟨_, Or.inl (BkStep.mk (gh := gh) hf hst hd), fun h' => absurd ⟨true, h'⟩ hm⟩
    · exact absurd hm' hm

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem Sys.Inf.proof_bk {M : Machine 𝔸 S W} {L : SSA.Pool.Env 𝔸 W Fml Z}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q} (h : (sys M sem L).Inf u) (gh : BkGh 𝔸) :
    (bkSys M sem L).Inf (u, gh) := by
  obtain ⟨f, hf0, htr, hmk⟩ := h.exists_seq
  let hg : ℕ → BkGh 𝔸 := fun i => Nat.rec gh
    (fun i g => Classical.choose (bk_tr_step (sem := sem) (f i) (f (i + 1)) g (htr i))) i
  have hgs : ∀ i, hg (i + 1) =
      Classical.choose (bk_tr_step (sem := sem) (f i) (f (i + 1)) (hg i) (htr i)) := fun _ => rfl
  have hspec : ∀ i, (bkSys M sem L).tr (f i, hg i) (f (i + 1), hg (i + 1)) ∧
      ((sys M sem L).move (f i) true (f (i + 1)) →
        (bkSys M sem L).move (f i, hg i) true (f (i + 1), hg (i + 1))) := by
    intro i
    rw [hgs]
    exact Classical.choose_spec (bk_tr_step (sem := sem) (f i) (f (i + 1)) (hg i) (htr i))
  have := Sys.Inf.of_seq (S := bkSys M sem L) (f := fun i => (f i, hg i)) (fun i => (hspec i).1)
    (fun i => by
      obtain ⟨j, hij, hj⟩ := hmk i
      exact ⟨j, hij, (hspec j).2 hj⟩) 0
  simpa [hf0, hg] using this

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

private theorem back_one (hS : BackStepOk M sem E fz own G Rs bs)
    (hM : BackMoveOk M sem E fz own G Rs bs)
    (v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸)
    (htr : (bkSys M sem (Env.lazyOf M sem E G Rs)).tr v v')
    (hout : v.1.2.1.out = FMap.empty) (hout' : v'.1.2.1.out = FMap.empty)
    (hsafe : SafeActs M v.1.2.1) (hpr : PrAt bs (lzOf v'.1.2.2))
    (hK : Known (Env.lazyOf M sem E G Rs) v.1.1 v.1.2.1 v.1.2.2)
    (hI : BackInvAt M sem E own G Rs v) (hI' : BackInvAt M sem E own G Rs v')
    (t : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (hB : LzBackT M sem E fz bs v.2 v.1.1 v.1.2.1
      ((Env.lazyOf M sem E G Rs).part v.1.2.2) (lzOf v.1.2.2) t.1 t.2.1 t.2.2) :
    ∃ t' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q,
      LzBackT M sem E fz bs v'.2 v'.1.1 v'.1.2.1
        ((Env.lazyOf M sem E G Rs).part v'.1.2.2) (lzOf v'.1.2.2) t'.1 t'.2.1 t'.2.2 ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach t t' ∧
      ((bkSys M sem (Env.lazyOf M sem E G Rs)).move v true v' → ∃ s₁ s₂,
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach t s₁ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move s₁ true s₂ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach s₂ t') := by
  obtain ⟨⟨D, σ, q⟩, gh⟩ := v
  obtain ⟨s', gh'⟩ := v'
  obtain ⟨D₀, σ₀, x₀⟩ := t
  by_cases hmv : (bkSys M sem (Env.lazyOf M sem E G Rs)).move ((D, σ, q), gh) true (s', gh')
  · obtain ⟨hm, hg⟩ := hmv
    dsimp only at hg
    subst hg
    obtain ⟨D'', σ'', x'', hB', -, hrun⟩ :=
      hM D σ q gh' true s' D₀ σ₀ x₀ hB hI hK hm hout hout' hpr hI'
    obtain ⟨s₁, s₂, h1, h2, h3⟩ := hrun rfl
    exact ⟨(D'', σ'', x''), hB', h1.trans ((Sys.Reach.move h2).trans h3),
      fun _ => ⟨s₁, s₂, h1, h2, h3⟩⟩
  · rcases htr with hs | ⟨acc, hm, hg⟩
    · obtain ⟨D'', σ'', x'', hr, hB'⟩ :=
        hS D σ q gh (s', gh') D₀ σ₀ x₀ hB hI hK hs hsafe hout' hpr hI'
      exact ⟨(D'', σ'', x''), hB', hr, fun h => absurd h hmv⟩
    · dsimp only at hg
      subst hg
      cases acc with
      | true => exact absurd ⟨hm, rfl⟩ hmv
      | false =>
        obtain ⟨D'', σ'', x'', hB', hrun, -⟩ :=
          hM D σ q gh' false s' D₀ σ₀ x₀ hB hI hK hm hout hout' hpr hI'
        exact ⟨(D'', σ'', x''), hB', hrun rfl, fun h => absurd h hmv⟩

theorem proof_backInv_of_seq (hI : BackInvOk M sem E own G Rs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty)
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (h0 : BackInvAt M sem E own G Rs (f 0)) : ∀ i, BackInvAt M sem E own G Rs (f i) := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih => exact hI (f i) (f (i + 1)) (htr i) (hK i) (hout i) (hout (i + 1)) ih

theorem proof_back_inf_of (hS : BackStepOk M sem E fz own G Rs bs)
    (hM : BackMoveOk M sem E fz own G Rs bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E fz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') := by
  let R : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) → Prop := fun i t =>
    LzBackT M sem E fz bs (f i).2 (f i).1.1 (f i).1.2.1
      ((Env.lazyOf M sem E G Rs).part (f i).1.2.2) (lzOf (f i).1.2.2) t.1 t.2.1 t.2.2
  have hstep := fun i (t : {t // R i t}) =>
    back_one hS hM (f i) (f (i + 1)) (htr i) (hout i) (hout (i + 1)) (hsafe i) (hpr (i + 1)) (hK i)
      (hInv i) (hInv (i + 1)) t.1 t.2
  let g : (i : ℕ) → {t // R i t} := fun i => Nat.rec (motive := fun i => {t // R i t})
    ⟨(D', σ', x'), h0⟩ (fun i t => ⟨Classical.choose (hstep i t),
      (Classical.choose_spec (hstep i t)).1⟩) i
  have hg : ∀ i, (g (i + 1)).1 = Classical.choose (hstep i (g i)) := fun _ => rfl
  have hspec : ∀ i, (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (g i).1 (g (i + 1)).1 ∧
      ((bkSys M sem (Env.lazyOf M sem E G Rs)).move (f i) true (f (i + 1)) → ∃ s₁ s₂,
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (g i).1 s₁ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move s₁ true s₂ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach s₂ (g (i + 1)).1) := by
    intro i
    rw [hg]
    exact (Classical.choose_spec (hstep i (g i))).2
  have := Sys.Inf.of_seq_reach (S := sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False))
    (f := fun i => (g i).1) (fun i => (hspec i).1)
    (fun i => by
      obtain ⟨j, hij, hj⟩ := hmk i
      exact ⟨j, hij, (hspec j).2 hj⟩) 0
  exact this

end SSA.V4648594c.SC.Pool
