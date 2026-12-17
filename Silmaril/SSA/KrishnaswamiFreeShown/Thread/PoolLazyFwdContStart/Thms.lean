module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdContStart.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdContStart

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdContStart.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.V4e6bef02.SC.Pool (resume_start_prod exists_fresh_pairs part_setThr_putTok slots_setThr_putTok supports_of_join supports_opt_of_val)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The `cont` from a start state is in the relation of (S3) after one lazy move**: θ' = θ, the
prophecy is the list of the pairs of the stand-ins, the ghost is empty. -/
theorem fwdContStart (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸) (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (F : E.Q → Prop) (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
    (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdContStartOk M sem E fz own G Rs F τz d Jr :=
  proof_fwdContStart E fz own G Rs F τz d Jr

end

end SSA.Ve2a996fe.SC.Pool
