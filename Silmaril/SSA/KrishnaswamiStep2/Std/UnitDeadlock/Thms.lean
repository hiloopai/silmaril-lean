module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.UnitDeadlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, emp)` it exits with the same. -/
theorem dlChild_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SSA.Std.SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      SSA.Std.dlEffC) :=
  proof_dlChild_der μ

theorem dlProg_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.dlEff) :=
  proof_dlProg_der

/-- The program is valid at its precondition. -/
theorem dlProg_valid : CValidReg
    (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
    (dlProg (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun h => h.1.1 rfl)
    (fun h => h.1.2 rfl) (dlProg_der (Ax := fun _ _ _ _ => False))).1

/-- **(N3).**  A program that has a type in the partial mode, without `eq-effect`, and that is
valid, whose unit has neither `nb` nor `ro`: a unit that leaks nothing can be stuck. -/
theorem n3 :
    CDerOn (specs 𝔸).lift (eff 𝔸) (fun _ _ _ _ => False) (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.dlEff) ∧
    ¬ CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
    ¬ CUnitReg .ro (dlProg (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  ⟨dlProg_der.mono fun _ _ h => h.1, n3_not_nb, n3_not_ro⟩

end

end SC.Std

end SSA.Vff77e904
