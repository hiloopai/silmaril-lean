module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.UnitPred.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Std.UnitDeadlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Specified.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (dlEff dlEffC SBase)
open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, emp)` it exits with the same. -/
theorem dlChild_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      dlEffC) :=
  proof_dlChild_der μ

/-- **The program has a type in the partial mode**: from `obs(⊤, ∅)` it exits with
`obs(⊤, ∅) ∗ emp`.  After its `acquire` the parent has `held_1(ℓ, emp)`, which is
`held_½(ℓ, emp) ∗ lock_½(ℓ, emp)`: the child takes the half that is not held.  (In the total mode
the `join` asks the level `1` of the child below the level `0` of the lock that the parent
holds.) -/
theorem dlProg_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) dlEff) :=
  proof_dlProg_der

/-- **(N3).**  A program that has a type in the partial mode, without `eq-effect`, and that is
valid, whose unit has neither `nb` nor `ro`: a unit that leaks nothing can be stuck. -/
theorem n3 :
    CDerOn (specs 𝔸).lift (eff 𝔸) (fun _ _ _ _ => False) (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) dlEff) ∧
    ¬ CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
    ¬ CUnitReg .ro (dlProg (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  ⟨dlProg_der, n3_not_nb, n3_not_ro⟩

end

end SC.Std

end SSA.Specified
