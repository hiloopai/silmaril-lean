module

public import Silmaril.SSA.KrishnaswamiValidity.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Example.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The formula `x ↦ n`, for a variable `x`, with the level `0`. -/
def cellF {Γ : Ctx sigD16} (x : Var Γ (.base .loc)) (n : ℕ) : FmlIn (thr 𝔸) Γ :=
  (BodyIn.pt (.var x) (numTD16 n)).fml 0

theorem cellF_assn {Γ : Ctx sigD16} (x : Var Γ (.base .loc)) (n : ℕ) :
    (cellF (𝔸 := 𝔸) x n).assn = liftA (thr 𝔸) (pt (.var x) (numTD16 n)) := fml_pt_assn _ _ _

/-- The child, over `x`: `write(x, 1); exit ()`. -/
def child1 : CTm (thr 𝔸) [Ty.base SBase.loc] (Comp.all9BA _) (.arr .unit) .reg :=
  .op SEOpD16.write (.pair (.var .z) (numTD16 1)) (.app .stoup .unit)

/-- The program: `let x = alloc(0); let a = fork[x ↦ 0, x ↦ 1] (write(x, 1); exit ()); join a;
let v = read(x); free(x); exit v`. -/
def prog1 : CTm (thr 𝔸) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 0)
    (.fork (cellF .z 0) (cellF .z 1) child1
      (.join (.var .z)
        (.op SEOpD16.read (.var (.s .z))
          (.op SEOpD16.free (.var (.s (.s .z)))
            (.app .stoup (.var (.s .z)))))))

/-- The postcondition of the program, over its result `v`: `v = 1 ∧ emp`. -/
def post1 : CAssn (thr 𝔸) [Ty.base SBase.val] := liftA (thr 𝔸) (isNum (.var .z) 1)

/-- The tree of the scheduler on the program. -/
def run1 :=
  SSA.run (St.init (Tree.forget ((prog1 (𝔸 := 𝔸)).den (PUnit.unit : (model 𝔸).env []))))

end

end SC.Std

end SSA.Designated
