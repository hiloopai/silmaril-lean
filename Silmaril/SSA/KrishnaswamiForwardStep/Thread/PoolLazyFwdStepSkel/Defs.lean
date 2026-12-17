module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackInvStep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepSkel.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The clause `phase` of `FwdAt`**: `ρ` is the pool of the real rest, `σro` the outbox of the real
pool of the round, `Dl` and `σl` the names known and the pool of the lazy side. -/
def FwdPhase (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (ρ : Cfg 𝔸 S W Fml Y) (σro : FMap 𝔸 (Zr × Part 𝔸 W Fml)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (Dl : Finset 𝔸) (σl : Cfg 𝔸 S W Fml Z) :
    Prop :=
  (ρ.pool = FMap.empty ∧
      ∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn ∧
        g = (SSA.SC.Pool.Env.liberal M sem E F).part x.env ∧
        PreStart M sem E G Rs F Dl σl g (LibSt.noFree x.env) sn) ∨
    (ρ.pool ≠ FMap.empty ∧ σro = FMap.empty ∧
      BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x)
        ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (E.part x.env.env))

end

end SSA.V15c66f83.SC.Pool
