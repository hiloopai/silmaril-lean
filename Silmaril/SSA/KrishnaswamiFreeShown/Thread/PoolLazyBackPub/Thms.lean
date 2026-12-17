module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackPub

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackPub.lean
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

/-- **The second move of a binding**: from a middle state the lazy environment has one move, which is
not marked; the target stays, and the relation is kept. -/
theorem back_move_inr_at {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {xg : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) × Part 𝔸 W Fml} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (H : BackHyp M sem E fz own G)
    (hB : LzBackT M sem E F fz bs gh D σ xg.2 xg.1 D' σ' x')
    (hI : BackInvAt M sem E own G Rs F ((D, σ, Sum.inr xg), gh))
    (hK : Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inr xg))
    (hm : (sys M sem (Env.lazyOf M sem E G Rs F)).move (D, σ, Sum.inr xg) acc v) (hpr : PrAt bs (lzOf v.2.2)) :
    acc = false ∧ LzBackT M sem E F fz bs gh v.1 v.2.1
      ((Env.lazyOf M sem E G Rs F).part v.2.2) (lzOf v.2.2) D' σ' x' :=
  proof_back_move_inr_at H hB hI hK hm hpr

/-- **The second move of a binding keeps the invariants of the source.** -/
theorem backInv_inr {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {xg : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) × Part 𝔸 W Fml} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (H : BackHyp M sem E fz own G)
    (hI : BackInvAt M sem E own G Rs F ((D, σ, Sum.inr xg), gh))
    (hK : Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inr xg))
    (hm : (sys M sem (Env.lazyOf M sem E G Rs F)).move (D, σ, Sum.inr xg) acc v) :
    BackInvAt M sem E own G Rs F (v, gh) :=
  proof_backInv_inr H hI hK hm

/-- **A private copy that is put keeps the invariants of the source.** -/
theorem backInv_pub (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml} {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {l : MvLbl 𝔸 W Fml Z}
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E F) y l x₁) (hhid : Disjoint l.names y.env.free) :
    BackInvRestAt M sem E own G F gh D σ (LzSt.shown y) z y ∅ ∅ l σ₁ (LzSt.shown x₁) x₁ :=
  proof_backInv_pub H hp hhid

/-- **Case 4: a private copy that is put: the target stays.** -/
theorem back_pub_at (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml} {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {l : MvLbl 𝔸 W Fml Z}
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E F) y l x₁) (hhid : Disjoint l.names y.env.free) :
    BackStayAt M sem E fz own G F bs gh D σ (LzSt.shown y) z y ∅ ∅ l σ₁ (LzSt.shown x₁) x₁ :=
  proof_back_pub_at H hp hhid

end

end SSA.Ve2a996fe.SC.Pool
