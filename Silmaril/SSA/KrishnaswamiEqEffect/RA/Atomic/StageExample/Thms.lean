module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.RA.Atomic.StageEraseRun.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Atomic.StageEff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.RA.Atomic.StageExample

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/Atomic/StageExample.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open _root_.SSA.Designated.RAV.Atomic _root_.SSA.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Designated.Ref.CAx (iThr 𝔸)}

local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : CRuleD16.NoRoInv _))

theorem casOnce_der (μ : Mode) :
    CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) (Vff77e904.RAV.Atomic.aEff (iThr 𝔸)) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ (.arr (.sum (.base SSA.Std.SBase.val) .unit) postC Fx.one) casOnce
        (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) :=
  proof_casOnce_der μ

theorem casOnce_run :
    RPoolTripleV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  proof_casOnce_run

theorem casOnce_returns (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) :=
  RunOrder.RAV.Atomic.returns_of_triple casOnce_run m V

theorem casOnce_er_run :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  proof_casOnce_er_run

theorem casOnce_er_returns (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (SSA.RAV.Atomic.mach 𝔸)
        (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
          ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))),
          Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV (SSA.RAV.Atomic.mach 𝔸)
        (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
          ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))),
          Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) :=
  RunOrder.RAV.Atomic.returns_of_triple casOnce_er_run m V

end

end RAV.Atomic

end SSA.Va743ddf4
