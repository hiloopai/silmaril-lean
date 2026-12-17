module

import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thms

/-! Independent clients of Neel Krishnaswami's revised SC interface.
See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.V4648594c.SC.Pool.Clients

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

/-- The two separately named index maps compute exactly the same functions. -/
theorem indexMaps {A : Type u} [DecidableEq A] (Pc P O R T : Finset A)
    (reads : A → Prop) [DecidablePred reads] :
    LIx.toR Pc P T = SSA.V35c1ddb8.SC.Pool.LIx.toR Pc P T ∧
      RIx.toL Pc P O R T reads = SSA.V35c1ddb8.SC.Pool.RIx.toL Pc P O R T reads :=
  ⟨rfl, rfl⟩

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- Project just the set of names, preserving the underlying pool and observer. -/
def project {L : SSA.Pool.Env 𝔸 W Fml Z}
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × SSA.V2a3fbcd1.SC.Pool.BkGh 𝔸) :
    (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸 :=
  (v.1, ⟨v.2.Pc⟩)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- Forgetting roots preserves each instrumented transition. This does
not transport the old source invariant. -/
theorem projectTransition {L : SSA.Pool.Env 𝔸 W Fml Z}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × SSA.V2a3fbcd1.SC.Pool.BkGh 𝔸}
    (h : (SSA.V2a3fbcd1.SC.Pool.bkSys M sem L).tr v w) :
    (bkSys M sem L).tr (project (L := L) v) (project (L := L) w) := by
  rcases h with h | ⟨acc, hm, hg⟩
  · cases h with
    | mk fit step fresh => exact Or.inl (BkStep.mk fit step fresh)
  · exact Or.inr ⟨acc, hm, congrArg (fun g => (⟨g.Pc⟩ : BkGh 𝔸)) hg⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- Conversely, any historical assignment of roots with the given history
extends over the same pool step. The erased successor agrees exactly. -/
theorem liftStep {L : SSA.Pool.Env 𝔸 W Fml Z}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸}
    (step : BkStep M sem L v w) (gh : SSA.V2a3fbcd1.SC.Pool.BkGh 𝔸) (eq : gh.Pc = v.2.Pc) :
    ∃ gh', SSA.V2a3fbcd1.SC.Pool.BkStep M sem L (v.1, gh) (w.1, gh') ∧ gh'.Pc = w.2.Pc := by
  cases step with
  | mk fit step fresh =>
    refine ⟨_, SSA.V2a3fbcd1.SC.Pool.BkStep.mk (gh := gh) fit step fresh, ?_⟩
    simp only [SSA.V2a3fbcd1.SC.Pool.BkGh.made, BkGh.made, eq]

/-- Start with the full relation. Use the independent source preservation
obligation to recover the invariant along the sequence. Choose the list
before asking for the two simulation proofs or the related target. -/
theorem chooseBeforeTransfer
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hI : BackInvOk M sem E own G Rs)
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (ha : ∀ c ∈ (lzOf (f 0).1.2.2).bound,
      c.1 ∉ (lzOf (f 0).1.2.2).wait ∧ c.2 ∉ (lzOf (f 0).1.2.2).wait) :
    ∃ bs, (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      ∀ D' σ' x', BackStepOk M sem E fz own G Rs bs → BackMoveOk M sem E fz own G Rs bs →
        LzBack M sem E fz own G bs (f 0).2 (f 0).1.1 (f 0).1.2.1
          ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x' →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') := by
  obtain ⟨bs, hp⟩ := prAt_of_seq htr hout ha
  refine ⟨bs, hp, ?_⟩
  intro D' σ' x' hS hM h0
  obtain ⟨ht, hi⟩ := LzBack.iff.mp h0
  exact back_inf_of hS hM htr hmk hout hsafe hp hK (backInv_of_seq hI htr hout hK hi) ht

end SSA.V4648594c.SC.Pool.Clients
