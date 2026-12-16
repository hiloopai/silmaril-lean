module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Example.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Example.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The child, over `x`: `write(x, 1); exit ()`. -/
def child19BA : CTm9BA (thrD16 𝔸) [Ty.base SBase.loc] (Comp.all9BA _) (.arr .unit) .reg :=
  .op SEOpD16.write (.pair (.var .z) (numTD16 1)) (.app .stoup .unit)

/-- The program: `let x = alloc(0); let a = fork[x ↦ 0, x ↦ 1] (write(x, 1); exit ()); join a;
let v = read(x); free(x); exit v`. -/
def prog19BA : CTm9BA (thrD16 𝔸) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 0)
    (.fork (cellFD16 .z 0) (cellFD16 .z 1) child19BA
      (.join (.var .z)
        (.op SEOpD16.read (.var (.s .z))
          (.op SEOpD16.free (.var (.s (.s .z)))
            (.app .stoup (.var (.s .z)))))))

/-- The effect of the child: `write · 1`. -/
def eff1c9BA : Fx := Fx.both Fx.detNb Fx.one

/-- The effect of the program: `alloc · fork · (child ∥ join · read · free · 1)`. -/
def eff19BA : Fx := Fx.both Fx.detNb (Fx.both Fx.nbOnly (Fx.both eff1c9BA
  (Fx.both Fx.none (Fx.both Fx.one (Fx.both Fx.detNb Fx.one)))))

/-- The tree of the scheduler on the program. -/
def run19BA :=
  SSA.run (St.init (Tree.forget ((prog19BA (𝔸 := 𝔸)).den (PUnit.unit : (modelD16 𝔸).env []))))

end

end Std

end SSA
