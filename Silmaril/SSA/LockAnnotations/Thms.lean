module

public import Silmaril.SSA.LockAnnotations.Defs
import Silmaril.Proofs.SSA.LockAnnotations

/-! Identical erasures and different annotated pool observations.
Independent proofs of Neel Krishnaswami's example in §4.16. -/

public section
namespace SSA.LockAnnotations

open Nom SepAlg Ref _root_.SSA.Std
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Both programs have the same typing and grade in either mode.
The proof works with any refined axiom table, including the empty one. -/
theorem typed {Ax : CAx9BA (thrD16 A)} (μ : Mode) (side : Bool) :
    CDerOn9BA (specsD16 A) (eff9BA A) Ax (fun _ => CRuleD16.NoDet)
      (.reg μ target (program side) entry (Fx.both Fx.nbOnly Fx.one)) :=
  Proofs.typed μ side

/-- The erased equation needs only reflexivity. -/
theorem erased : (program (A := A) false).er = (program (A := A) true).er := rfl

/-- Semantic validity at the common entry and exit. -/
theorem valid (side : Bool) : CValidReg9BA target (program (A := A) side) entry :=
  Proofs.valid side

/-- No typed context with the standard axioms distinguishes the scheduler
outcomes. Both sides are fault-free, even allowing effect transfer. -/
theorem contextual (rules : Bool → CRuleD16 → Prop) :
    CtxEqAt (specsD16 A) (eff9BA A) (ax9BA A) rules target entry
      (program false) (program true) :=
  Proofs.contextual rules

/-- R1 fails in the standard model. The final pool table records which
cell was deposited. -/
theorem different : ¬ PoolEqAt9BA (program (A := A) false) (program true) entry :=
  Proofs.different

/-- Exclude every derivation of the outer refined equation with the
standard rules excluding determinism and unmeasured fix uniformity. -/
theorem no_equation :
    ¬ CDerOn9BA (specsD16 A) (eff9BA A) (ax9BA A) (fun _ => CRuleD16.NoDet)
      (.eqReg true target (program false) (program true) entry) :=
  Proofs.no_equation

end SSA.LockAnnotations
