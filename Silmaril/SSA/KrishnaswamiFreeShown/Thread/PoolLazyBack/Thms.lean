module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBack.lean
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The names seen: those had for good are seen (from `libFix`). -/
theorem BackInv.seenG {Q : Type u} [MulAction (FinPerm 𝔸) Q] {sem : Fml → Set (Part 𝔸 W Fml)}
    {own : W → Finset 𝔸} {G : Finset 𝔸} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : G ⊆ x.seen :=
  BackInv.proof_seenG hI

/-- The names seen support the state of the liberal environment (from `libFix`). -/
theorem BackInv.seenEnv {Q : Type u} [MulAction (FinPerm 𝔸) Q] {sem : Fml → Set (Part 𝔸 W Fml)}
    {own : W → Finset 𝔸} {G : Finset 𝔸} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : Supports (↑x.seen : Set 𝔸) x.env :=
  BackInv.proof_seenEnv hI

/-- The names seen are known: a set of names that supports the state has the names seen
(`LzSt.seen_subset`; at a state of the lazy environment, `supports_lzOf` of `Known.state`). -/
theorem BackInv.seenD {Q : Type u} [MulAction (FinPerm 𝔸) Q] {sem : Fml → Set (Part 𝔸 W Fml)}
    {own : W → Finset 𝔸} {G : Finset 𝔸} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (_hI : BackInv sem own G gh D σ x gL gE) (hx : Supports (↑D : Set 𝔸) x) : x.seen ⊆ D :=
  BackInv.proof_seenD _hI hx

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

/-- The relation with the invariants is what it says of the target, and the invariants. -/
theorem LzBack.iff {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {bs : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} :
    LzBack M sem E F fz own G bs gh D σ g x D' σ' x' ↔
      LzBackT M sem E F fz bs gh D σ g x D' σ' x' ∧
        BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
          (E.part x.env.env) :=
  LzBack.proof_iff

end

end SSA.Ve2a996fe.SC.Pool
