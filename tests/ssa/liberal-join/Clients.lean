module

import Silmaril.SSA.KrishnaswamiLazyBackStart.Thms
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thms

/-! Independent applications of Neel Krishnaswami's SC entry, pool-step
and live-run theorems. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V6807f849.Sys.Clients

/-- Progress may be a step or a marked move, arbitrarily late on one path. -/
theorem live_iff {St : Type*} (S : SSA.Sys St) (s : St) :
    (live S).Inf s ↔
      ∃ f : ℕ → St, f 0 = s ∧ (∀ i, S.tr (f i) (f (i + 1))) ∧
        ∀ i, ∃ j, i ≤ j ∧ (S.step (f j) (f (j + 1)) ∨ S.move (f j) true (f (j + 1))) := by
  refine ⟨live_inf_seq, ?_⟩
  rintro ⟨f, rfl, path, later⟩
  apply live_inf_of_seq (f := f) (fun i => .single (path i)) _ 0
  intro i
  obtain ⟨j, h, hm⟩ := later i
  exact ⟨j, h, _, _, .refl _, hm, .refl _⟩

end SSA.V6807f849.Sys.Clients

namespace SSA.V6807f849.SC.Pool.Clients

universe u

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- The three shared statements at dd41cec8 accept the original invariant. -/
theorem parkedBeforeRevision {gh : BkGh 𝔸} {gL gE : Part 𝔸 W Fml}
    (h : V292a0645.SC.Pool.BackInv sem own G gh D σ x gL gE) :
    Sub x.park x.prod :=
  Vdd41cec8.SC.Pool.BackInv.park_sub h

/-- Use knowledge before an actual system move to obtain the postcondition
of the entry theorem. The thread and pool premises identify the continuation. -/
theorem invariantAfterContinuation (H : BackHyp M sem E fz own G)
    {σ' : Cfg 𝔸 S W Fml Z} {g z₀ : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml} {tk : Option Fml}
    (pre : PreStart M sem E G Rs D σ g o sn) (fit : FitsAt sem σ g z₀)
    (thread : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G Rs
      (LzSt.start S Y g o sn) B N (.cont s z r tk) x)
    (pool : Move sem σ g (.cont s z r tk) σ' x.shown) (after : Fits sem σ' x.shown)
    (fresh : Disjoint B (D ∪ supp (𝔸 := 𝔸) z₀.1))
    (mv : (sys M sem (Env.lazyOf M sem E G Rs)).move (D, σ, Sum.inl (LzSt.start S Y g o sn))
      false (D ∪ N ∪ supp (𝔸 := 𝔸) z₀.1, σ', Sum.inl x)) :
    BackInvAt M sem E own G Rs ((D ∪ N ∪ supp (𝔸 := 𝔸) z₀.1, σ', Sum.inl x), ⟨∅⟩) := by
  have h := PreStart.backStart H pre fit thread pool after fresh (pre.known.move mv)
  exact BackStart.inv H h

/-- The very pool returned by the stronger entry theorem admits the run.
The extra separation premise concerns the old outbox. -/
theorem runAtRenamedRest (H : BackHyp M sem E fz own G) (h : BackStart M sem E own G Rs D σ x)
    (apart : Disjoint σ.pool.dom x.env.pool.out.dom)
    (hi : (sys M sem (Env.lazyOf M sem E G Rs)).Inf (D, σ, Sum.inl x))
    (out : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (safe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    ∃ bs o, PrAt bs x ∧ LibOk E G o ∧
      let D' := D ∪ (bs.map Prod.snd).toFinset
      let σ' := (bdPerm bs • x.pool).withTbl σ.toTbl
      LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x D' σ' o ∧
        Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) D' σ' o ∧
        o.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', o) := by
  obtain ⟨bs, hp, all⟩ := back_inf H hi out safe h.known (BackStart.inv H h)
  obtain ⟨o, hr, hk, hf, ho⟩ := BackStart.target_ok H h (out _ (.refl _)) apart hp
  exact ⟨bs, o, hp, ho, hr, hk, hf, all _ _ _ hr⟩

/-- Match a pool step and transfer a resulting bottom thread. These two
author theorems do not require the observer-move clause of LibJoinOk. -/
theorem stepToBot (H : BackHyp M sem E fz own G)
    {π : FinPerm 𝔸} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (h : LibJoinX M sem E G π v u m) (hs : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).step v v')
    (hb : v'.2.1.AtBot) :
    ∃ π' u' m', (sys M sem E).step u u' ∧ LibJoinX M sem E G π' v' u' m' ∧ u'.2.1.AtBot := by
  obtain ⟨π', u', m', ht, hr⟩ := libJoinX_step H.w1 H.equiv H.noInv H.semEq H.named h hs
  exact ⟨π', u', m', ht, hr, libJoin_atBot hr.base hb⟩

end SSA.V6807f849.SC.Pool.Clients
