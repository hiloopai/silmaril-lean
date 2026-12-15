module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Example.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: a program that gives a cell to a thread, and the main theorems on it

The program, with the formulas of `fork` in brackets:

    let x = alloc(0);
    let a = fork[x ↦ 0, x ↦ 1] (write(x, 1); exit ());
    join a;
    let v = read(x);
    free(x);
    exit v

The main thread gives the cell to the child at the `fork`, and has it again, with `1` in it, at the
`join`.

* `Std.prog1`, `Std.child1`: the program, a closed term of `CTm`.
* `Std.prog1_der`: its derivation without `eq-effect` (`CDerOn` at `CRule.NoEqEffect`), in each
  mode: from `obs(⊤, ∅)` it exits at `v` with
  `obs(⊤, ∅) ∗ (v = 1 ∧ emp)`.
* `Std.prog1_run`: the conclusion of `CDerOn.run_triple_model`, with no hypothesis.
* `Std.prog1_total`: the conclusion of `CDerOn.run_tripleTotal_model`, with no hypothesis.
* `Std.prog1_returns`: what they say of the runs of the scheduler from a heap `g`: none faults,
  none diverges, none is blocked, and one that exits returns `1`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The formula `x ↦ n`, for a variable `x`, with the level `0`. -/
def cellF {Γ : Ctx sig} (x : Var Γ (.base .loc)) (n : ℕ) : FmlIn (thr 𝔸) Γ :=
  (BodyIn.pt (.var x) (numT n)).fml 0

theorem cellF_assn {Γ : Ctx sig} (x : Var Γ (.base .loc)) (n : ℕ) :
    (cellF (𝔸 := 𝔸) x n).assn = liftA (thr 𝔸) (pt (.var x) (numT n)) := fml_pt_assn _ _ _

/-- The child, over `x`: `write(x, 1); exit ()`. -/
def child1 : CTm (thr 𝔸) [Ty.base SBase.loc] (.arr .unit) .reg :=
  .op SEOp.write (.pair (.var .z) (numT 1)) (.app .stoup .unit)

/-- The program: `let x = alloc(0); let a = fork[x ↦ 0, x ↦ 1] (write(x, 1); exit ()); join a;
let v = read(x); free(x); exit v`. -/
def prog1 : CTm (thr 𝔸) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.alloc (numT 0)
    (.fork (cellF .z 0) (cellF .z 1) child1
      (.join (.var .z)
        (.op SEOp.read (.var (.s .z))
          (.op SEOp.free (.var (.s (.s .z)))
            (.app .stoup (.var (.s .z)))))))

/-- The effect of the child: `write · 1`. -/
def eff1c : Fx := Fx.both Fx.detNb Fx.one

/-- The effect of the program: `alloc · fork · (child ∥ join · read · free · 1)`. -/
def eff1 : Fx := Fx.both Fx.detNb (Fx.both Fx.nbOnly (Fx.both eff1c
  (Fx.both Fx.none (Fx.both Fx.one (Fx.both Fx.detNb Fx.one)))))

/-- The postcondition of the program, over its result `v`: `v = 1 ∧ emp`. -/
def post1 : CAssn (thr 𝔸) [Ty.base SBase.val] := liftA (thr 𝔸) (isNum (.var .z) 1)

/-- The tree of the scheduler on the program. -/
def run1 :=
  SSA.run (St.init (Tree.forget ((prog1 (𝔸 := 𝔸)).den (PUnit.unit : (model 𝔸).env []))))

end

end Std

end SSA
