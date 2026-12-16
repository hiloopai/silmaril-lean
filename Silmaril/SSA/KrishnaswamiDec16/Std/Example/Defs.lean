module

public import Silmaril.SSA.KrishnaswamiRevised.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Example.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAxD16 (thrD16 𝔸)}

/-- The formula `x ↦ n`, for a variable `x`, with the level `0`. -/
def cellFD16 {Γ : Ctx sigD16} (x : Var Γ (.base .loc)) (n : ℕ) : FmlInD16 (thrD16 𝔸) Γ :=
  (BodyInD16.pt (.var x) (numTD16 n)).fml 0

theorem cellF_assnD16 {Γ : Ctx sigD16} (x : Var Γ (.base .loc)) (n : ℕ) :
    (cellFD16 (𝔸 := 𝔸) x n).assn = liftAD16 (thrD16 𝔸) (ptD16 (.var x) (numTD16 n)) := fml_pt_assnD16 _ _ _

/-- The child, over `x`: `write(x, 1); exit ()`. -/
def child1D16 : CTmD16 (thrD16 𝔸) [Ty.base SBase.loc] (.arr .unit) .reg :=
  .op SEOpD16.write (.pair (.var .z) (numTD16 1)) (.app .stoup .unit)

/-- The program: `let x = alloc(0); let a = fork[x ↦ 0, x ↦ 1] (write(x, 1); exit ()); join a;
let v = read(x); free(x); exit v`. -/
def prog1D16 : CTmD16 (thrD16 𝔸) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 0)
    (.fork (cellFD16 .z 0) (cellFD16 .z 1) child1D16
      (.join (.var .z)
        (.op SEOpD16.read (.var (.s .z))
          (.op SEOpD16.free (.var (.s (.s .z)))
            (.app .stoup (.var (.s .z)))))))

/-- The effect of the child: `write · 1`. -/
def eff1cD16 : SFx := SFx.both SFx.detNb SFx.one

/-- The effect of the program: `alloc · fork · (child ∥ join · read · free · 1)`. -/
def eff1D16 : SFx := SFx.both SFx.detNb (SFx.both SFx.nbOnly (SFx.both eff1cD16
  (SFx.both SFx.none (SFx.both SFx.one (SFx.both SFx.detNb SFx.one)))))

/-- The postcondition of the program, over its result `v`: `v = 1 ∧ emp`. -/
def post1D16 : CAssnD16 (thrD16 𝔸) [Ty.base SBase.val] := liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 1)

/-- The tree of the scheduler on the program. -/
def run1D16 :=
  SSA.run (St.init (Tree.forget ((prog1D16 (𝔸 := 𝔸)).den (PUnit.unit : (modelD16 𝔸).env []))))

end

end Std

end SSA
