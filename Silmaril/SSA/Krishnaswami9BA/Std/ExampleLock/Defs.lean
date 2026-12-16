module

public import Silmaril.SSA.KrishnaswamiDec16.Std.ExampleLock.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/ExampleLock.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The child, over `ℓ` and `x`: `acquire ℓ; write(x, 1); release ℓ; exit ()`. -/
def child29BA : CTm9BA (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z)
    (.op SEOpD16.write (.pair (.var (.s .z)) (numTD16 1))
      (.release (.var (.s .z)) (.app .stoup .unit)))

/-- The main thread after its `acquire`, over `a`, `ℓ` and `x`:
`let v = read(x); release ℓ; join a; destroy ℓ; free(x); exit v`. -/
def rest29BA : CTm9BA (thrD16 𝔸) [Ty.base SBase.tid, Ty.base SBase.lck, Ty.base SBase.loc] (Comp.all9BA _)
    (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var (.s (.s .z)))
    (.release (.var (.s (.s .z)))
      (.join (.var (.s .z))
        (.destroy (.var (.s (.s .z)))
          (.op SEOpD16.free (.var (.s (.s (.s .z))))
            (.app .stoup (.var (.s .z)))))))

/-- `rest2`, over one more variable, which is a ghost variable: the value of the cell, which the
rule `∃` gives.  Its text is that of `rest2`. -/
def rest2W9BA : CTm9BA (thrD16 𝔸)
    [Ty.base SBase.val, Ty.base SBase.tid, Ty.base SBase.lck, Ty.base SBase.loc]
    (Comp.g (Comp.all9BA _)) (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var (.s (.s .z)))
    (.release (.var (.s (.s .z)))
      (.join (.var (.s .z))
        (.destroy (.var (.s (.s .z)))
          (.op SEOpD16.free (.var (.s (.s (.s .z))))
            (.app .stoup (.var (.s .z)))))))

theorem rest2_wkG : (rest29BA (𝔸 := 𝔸)).wkG (A := Ty.base SBase.val) = rest2W9BA := rfl

/-- The program. -/
def prog29BA : CTm9BA (thrD16 𝔸) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 0)
    (.newlock lockRD16
      (.fork halfFD16 halfFD16 child29BA
        (.acquire (.var (.s .z)) rest29BA)))

/-- The effect of the child: `acquire · write · release · 1`. -/
def eff2c9BA : Fx := Fx.both Fx.none (Fx.both Fx.detNb (Fx.both Fx.nbOnly Fx.one))

/-- The effect of the program:
`alloc · newlock · fork · (child ∥ acquire · read · release · join · destroy · free · 1)`. -/
def eff29BA : Fx := Fx.both Fx.detNb (Fx.both Fx.nbOnly (Fx.both Fx.nbOnly (Fx.both eff2c9BA
  (Fx.both Fx.none (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
    (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))))))

/-- The tree of the scheduler on the program. -/
def run29BA :=
  SSA.run (St.init (Tree.forget ((prog29BA (𝔸 := 𝔸)).den (PUnit.unit : (modelD16 𝔸).env []))))

end

end Std

end SSA
