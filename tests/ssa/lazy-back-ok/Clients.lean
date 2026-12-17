module

import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thms
import Silmaril.SSA.KrishnaswamiLazyBackOk.Thms

/-! Independent clients of Neel Krishnaswami's SC backward simulation.
See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.V292a0645.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

/-- The two separately named index maps compute exactly the same functions. -/
theorem indexMaps {A : Type u} [DecidableEq A] (Pc P O R T : Finset A)
    (reads : A → Prop) [DecidablePred reads] :
    LIx.toR Pc P T = SSA.V4648594c.SC.Pool.LIx.toR Pc P T ∧
      RIx.toL Pc P O R T reads = SSA.V4648594c.SC.Pool.RIx.toL Pc P O R T reads :=
  ⟨rfl, rfl⟩

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

omit [Nominal 𝔸 Z] in
/-- An earlier entry proof at the same data can still supply the target half. -/
theorem sameTarget (bs : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q) :
    LzBackT M sem E fz bs gh D σ g x D' σ' x' ↔
      SSA.V4648594c.SC.Pool.LzBackT M sem E fz bs gh D σ g x D' σ' x' :=
  Iff.rfl

/-- All three conclusions use the same hypotheses and the same observer. -/
theorem obligations (H : BackHyp M sem E fz own G) (bs : List (𝔸 × 𝔸)) :
    BackInvOk M sem E own G Rs ∧
    BackStepOk M sem E fz own G Rs bs ∧ BackMoveOk M sem E fz own G Rs bs :=
  ⟨backInvOk H, backStepOk H, backMoveOk H⟩

/-- A separate construction for every admissible list suffices. Keep the selected
list and the relation in the conclusion so the resulting run has a specified start. -/
theorem runFromRelated (H : BackHyp M sem E fz own G)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q}
    (run : (sys M sem (Env.lazyOf M sem E G Rs)).Inf u)
    (out : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach u v → v.2.1.out = FMap.empty)
    (safe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach u v → SafeActs M v.2.1)
    (known : Known (Env.lazyOf M sem E G Rs) u.1 u.2.1 u.2.2)
    (init : BackInvAt M sem E own G Rs (u, ⟨∅⟩))
    (starts : ∀ bs, PrAt bs (lzOf u.2.2) → ∃ D σ x,
      LzBackT M sem E fz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs).part u.2.2)
        (lzOf u.2.2) D σ x) :
    ∃ bs D σ x, PrAt bs (lzOf u.2.2) ∧
      LzBackT M sem E fz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs).part u.2.2)
        (lzOf u.2.2) D σ x ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D, σ, x) := by
  obtain ⟨bs, predicted, follow⟩ := back_inf H run out safe known init
  obtain ⟨D, σ, x, rel⟩ := starts bs predicted
  exact ⟨bs, D, σ, x, predicted, rel, follow D σ x rel⟩

end SSA.V292a0645.SC.Pool.Clients
