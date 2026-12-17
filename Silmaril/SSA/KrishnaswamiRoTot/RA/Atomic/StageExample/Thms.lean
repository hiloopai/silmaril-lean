module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Comparison.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.Atomic.StageEraseRun.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.RA.Atomic.StageExample.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.RA.Atomic.StageExample

/-!
# The one-attempt CAS program

[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/Atomic/StageExample.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open _root_.SSA.Designated.RAV.Atomic _root_.SSA.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Designated.Ref.CAx (iThr 𝔸)}

/-- The original CAS typing lifts to the new four-exclusion rule set at either mode. -/
theorem casOnce_der (μ : Mode) :
    CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) (Vff77e904.RAV.Atomic.aEff (iThr 𝔸)) Ax (fun _ => CRule.NoRoInv)
      (.reg μ (.arr (.sum (.base SSA.Std.SBase.val) .unit) postC Fx.one) casOnce
        (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) :=
  proof_casOnce_der μ

/-- Framed partial correctness with the ghost step. -/
theorem casOnce_run :
    RPoolTripleV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_inst CRule.noRo_noRoInv (fun _ h => h.2.2.1 rfl) (fun _ h => h.2.2.2 rfl)
    (casOnce_der (Ax := fun _ _ _ _ => False) .part) fun _ e => by
      obtain rfl := e
      exact ⟨rfl, rfl⟩

/-- No fault. Any exit returns unit or the integer 1. -/
theorem casOnce_returns (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) :=
  RunOrder.RAV.Atomic.returns_of_triple casOnce_run m V

/-- Framed partial correctness for the erased program on stage actions alone. -/
theorem casOnce_er_run :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_er_inst CRule.noRo_noRoInv (fun _ h => h.2.2.1 rfl) (fun _ h => h.2.2.2 rfl)
    (casOnce_der (Ax := fun _ _ _ _ => False) .part) fun _ e => by
      obtain rfl := e
      exact ⟨rfl, rfl⟩

/-- The same alternatives for every exit of the erased CAS. -/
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

end SSA.V029ee33c
