module

public import Silmaril.SSA.Krishnaswami9BA.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.UnitPred.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Std.UnitDeadlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, emp)` it exits with the same. -/
theorem Graded.dlChild_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      dlEffC) :=
  Graded.proof_dlChild_der μ

/-- **The program has a type in the partial mode**: from `obs(⊤, ∅)` it exits with
`obs(⊤, ∅) ∗ emp`.  After its `acquire` the parent has `held_1(ℓ, emp)`, which is
`held_½(ℓ, emp) ∗ lock_½(ℓ, emp)`: the child takes the half that is not held.  (In the total mode
the `join` asks the level `1` of the child below the level `0` of the lock that the parent
holds.) -/
theorem Graded.dlProg_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit] ⊤ ∅).star AssnD16.emp) Fx.one)
      dlProg (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) dlEff) :=
  Graded.proof_dlProg_der

/-- The program is valid at its precondition. -/
theorem Graded.dlProg_valid : CValidReg9BA
    (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit] ⊤ ∅).star AssnD16.emp) Fx.one)
    (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) (fun h => h.1 rfl)
    (fun h => h.2 rfl) (Graded.dlProg_der (Ax := fun _ _ _ _ => False))).1

/-- **(N3).**  A program that has a type in the partial mode, without `eq-effect`, and that is
valid, whose unit has neither `nb` nor `ro`: a unit that leaks nothing can be stuck. -/
theorem Graded.n3 :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (fun _ _ _ _ => False) (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit] ⊤ ∅).star AssnD16.emp) Fx.one)
      dlProg (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) dlEff) ∧
    ¬ CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ∧
    ¬ CUnitReg .ro (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  ⟨Graded.dlProg_der, n3_not_nb, n3_not_ro⟩

end

end Std

end SSA
