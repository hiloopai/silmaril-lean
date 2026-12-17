module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyPreStart.lean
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

/-- **The move in which the rest goes on from a result gives the first state of the step back.**
The hypotheses after `hP` are what the move of the system has (`EMove`): the whole before the move,
the move of the lazy environment, the move of the pool, the fit after it, and the stand-ins are new
for the names known and for the whole; and the names known after it (`Known.move`). -/
theorem PreStart.backStart {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (H : BackHyp M sem E fz own G) {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {g z₀ : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (hF : FitsAt sem σ g z₀)
    (hm : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B N
      (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' (LzSt.shown x₁))
    (hfit : Fits sem σ' (LzSt.shown x₁))
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z₀.1))
    (hK : Known (Env.lazyOf M sem E G Rs F) (D ∪ N ∪ supp (𝔸 := 𝔸) z₀.1) σ' (Sum.inl x₁)) :
    BackStart M sem E own G Rs F (D ∪ N ∪ supp (𝔸 := 𝔸) z₀.1) σ' x₁ :=
  PreStart.proof_backStart H hP hF hm hmv hfit hd hK

end

end SSA.Ve2a996fe.SC.Pool
