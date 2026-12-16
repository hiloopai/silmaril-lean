module

public import Silmaril.SSA.KrishnaswamiValidity.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Std.UnitPred.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-! ## The program -/

/-- The formula of the lock: `emp`, with the level `0`. -/
def empR : FmlIn (thr 𝔸) [] := (BodyIn.emp).fml 0

/-- `lock_½(ℓ, emp)`, over `ℓ`, with the level `1`: what the child has at its start and at its
end. -/
def halfE : FmlIn (thr 𝔸) [Ty.base SBase.lck] :=
  ((BodyIn.emp (Γ := [])).wk.lock (1 / 2) half_pos' half_le_one (.var .z) 0).fml 1

/-- The child, over `ℓ`: `acquire ℓ; release ℓ; exit ()`. -/
def dlChild : CTm (thr 𝔸) [Ty.base SBase.lck] (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z) (.release (.var .z) (.app .stoup .unit))

/-- The program. -/
def dlProg : CTm (thr 𝔸) [] .nil (.arr .unit) .reg :=
  .newlock empR
    (.acquire (.var .z)
      (.fork halfE halfE dlChild
        (.join (.var .z)
          (.release (.var (.s .z))
            (.destroy (.var (.s .z)) (.app .stoup .unit))))))

end

end SC.Std

end SSA.Interpreted
