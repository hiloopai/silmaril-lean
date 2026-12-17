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

/-! At dd41cec8a03d018d53a21f7d05d5f870e5e3cc3f these three new results in
Neel Krishnaswami's `lean/SSA/SC/Thread/PoolLazyBackShared.lean` use the
50-field invariant. The short transports through `invariant_iff` are
Silmaril's proofs of his earlier statements. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vdd41cec8.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}

/-- The tokens parked are in the product. -/
theorem BackInv.park_sub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : V292a0645.SC.Pool.BackInv sem own G gh D σ x gL gE) : Sub x.park x.prod :=
  V6807f849.SC.Pool.BackInv.park_sub (Comparison.invariant_iff.mp hI).1

/-- The permutation of the bindings to come fixes the names of the own table. -/
theorem BackInv.fix_own {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} (hI : V292a0645.SC.Pool.BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) :
    (∀ ℓ, (bdPerm pre • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (bdPerm pre • ·)) ∧
      (∀ a, (bdPerm pre • x.pool).th.val a = (x.pool.th.val a).map (bdPerm pre • ·)) :=
  V6807f849.SC.Pool.BackInv.fix_own (Comparison.invariant_iff.mp hI).1 hP

/-- **The names of the target**: the pool of the target is supported by the names known and the names
bound later, and the part of the liberal environment of the target by the names known. -/
theorem target_supports (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hP : Proph pre y)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hInv : V292a0645.SC.Pool.BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y) :
    Supports (↑(D ∪ (pre.map Prod.snd).toFinset) : Set 𝔸) σ' ∧
      Supports (↑D : Set 𝔸) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') :=
  V6807f849.SC.Pool.target_supports H hP hPool hTbl hLib (Comparison.invariant_iff.mp hInv).1 hσD hyD

end SSA.Vdd41cec8.SC.Pool
