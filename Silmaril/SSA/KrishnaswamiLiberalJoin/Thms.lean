module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Defs
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Run.SysLive.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyPreStart.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLiberalJoinOk.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin.Comparison

/-! Neel Krishnaswami's generic live-run lemmas, SC entry and conditional
backward simulation, and the pool-step case of the liberal merge at 6807f849. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool.Comparison

open _root_.SSA.Pool Nom
open _root_.SSA.SC.Pool (LibSt)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Q : Type u} [MulAction (FinPerm 𝔸) Q] {sem : Fml → Set (Part 𝔸 W Fml)}
  {own : W → Finset 𝔸} {G D : Finset 𝔸} {gh : BkGh 𝔸} {σ : Cfg 𝔸 S W Fml Z}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}

/-- Independent comparison. The only additional fact needed to recover
the earlier invariant is the bound on the seen names. -/
theorem invariant_iff :
    V292a0645.SC.Pool.BackInv sem own G gh D σ x gL gE ↔
      BackInv sem own G gh D σ x gL gE ∧ x.seen ⊆ D :=
  proof_invariant_iff

/-- In particular the invariants agree when the known names support the state. -/
theorem invariant_iff_of_support (hx : Supports (↑D : Set 𝔸) x) :
    V292a0645.SC.Pool.BackInv sem own G gh D σ x gL gE ↔ BackInv sem own G gh D σ x gL gE :=
  invariant_iff.trans ⟨And.left, fun h => ⟨h, h.seenD hx⟩⟩

end SSA.V6807f849.SC.Pool.Comparison
