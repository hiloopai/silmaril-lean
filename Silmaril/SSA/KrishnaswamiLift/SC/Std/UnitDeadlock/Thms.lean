module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLift.SC.Std.UnitDeadlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (SBase dlEff dlEffC)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : CAx (thr 𝔸)}

/-- Type the child that needs a share of the lock. -/
theorem dlChild_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      dlEffC) :=
  Proofs.dlChild_der μ

/-- Type the partial program that joins the child while holding the lock. -/
theorem dlProg_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) dlEff) :=
  Proofs.dlProg_der

/-- A partial typing with no heap axioms can lack both unit predicates nb and ro. -/
theorem n3 :
    CDerOn (specs 𝔸).lift (eff 𝔸) (fun _ _ _ _ => False) (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) dlEff) ∧
    ¬ CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
    ¬ CUnitReg .ro (dlProg (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  ⟨dlProg_der.mono fun _ _ h => h.1, n3_not_nb, n3_not_ro⟩

end SSA.V2cf150ea.SC.Std
