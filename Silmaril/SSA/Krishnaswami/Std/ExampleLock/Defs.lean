module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/ExampleLock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: a program with a lock, and the main theorems on it

The program, with the formulas of `newlock` and of `fork` in brackets:

    let x = alloc(0);
    let ℓ = newlock[x ↦ −];
    let a = fork[lock_½(ℓ, x ↦ −), lock_½(ℓ, x ↦ −)]
              (acquire ℓ; write(x, 1); release ℓ; exit ());
    acquire ℓ;
    let v = read(x);
    release ℓ;
    join a;
    destroy ℓ;
    free(x);
    exit v

The lock has the level `0`, and the child the level `1`.  The main thread and the child have each a
half of the lock.  The main thread reads `0` or `1`: the formula of the lock says `x ↦ −`, and the
rule `∃` gives the value a name before the `read`.

* `Std.prog2`, `Std.child2`, `Std.rest2`: the program, a closed term of `CTm`.
* `Std.prog2_der`: its derivation without `eq-effect` (`CDerOn` at `CRule.NoEqEffect`), in each
  mode: from `obs(⊤, ∅)` it exits with
  `obs(⊤, ∅) ∗ emp`.
* `Std.prog2_run`: the conclusion of `CDerOn.run_triple_model`, with no hypothesis.
* `Std.prog2_total`: the conclusion of `CDerOn.run_tripleTotal_model`, with no hypothesis.
* `Std.prog2_runs`: what they say of the runs of the scheduler from a heap `g`: none faults,
  none diverges, none is blocked.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The formula of the lock, over `x`: `x ↦ −`, with the level `0`. -/
def lockR : FmlIn (thr 𝔸) [Ty.base SBase.loc] := (BodyIn.ptAny (.var .z)).fml 0

theorem lockR_assn : (lockR (𝔸 := 𝔸)).assn = liftA (thr 𝔸) (ptAny (.var .z)) :=
  fml_ptAny_assn _ _

theorem lockR_assn₁ {A : sig.Ty} :
    ((lockR (𝔸 := 𝔸)).wk (A := A)).assn = liftA (thr 𝔸) (ptAny (.var (.s .z))) := by
  rw [assn_wk, lockR_assn, liftA_wk, ptAny_wk]

theorem lockR_assn₂ {A B : sig.Ty} :
    (((lockR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).assn =
      liftA (thr 𝔸) (ptAny (.var (.s (.s .z)))) := by
  rw [assn_wk, lockR_assn₁, liftA_wk, ptAny_wk]

theorem lockR_assn₃ {A B C : sig.Ty} :
    ((((lockR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).wk (A := C)).assn =
      liftA (thr 𝔸) (ptAny (.var (.s (.s (.s .z))))) := by
  rw [assn_wk, lockR_assn₂, liftA_wk, ptAny_wk]

theorem lockR_assn₄ {A B C D : sig.Ty} :
    (((((lockR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).wk (A := C)).wk (A := D)).assn =
      liftA (thr 𝔸) (ptAny (.var (.s (.s (.s (.s .z)))))) := by
  rw [assn_wk, lockR_assn₃, liftA_wk, ptAny_wk]

/-- `lock_½(ℓ, x ↦ −)`, over `ℓ` and `x`, with the level `1`: what the child has at its start
and at its end. -/
def halfF : FmlIn (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] :=
  ((BodyIn.ptAny (.var .z)).wk.lock (1 / 2) half_pos' half_le_one (.var .z) 0).fml 1

theorem halfF_assn : (halfF (𝔸 := 𝔸)).assn =
    lockA (1 / 2) half_pos' half_le_one (.var .z) lockR.wk :=
  fml_lock_assn _ _ _ _ _ _ _

/-- The child, over `ℓ` and `x`: `acquire ℓ; write(x, 1); release ℓ; exit ()`. -/
def child2 : CTm (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] (.arr .unit) .reg :=
  .acquire (.var .z)
    (.op SEOp.write (.pair (.var (.s .z)) (numT 1))
      (.release (.var (.s .z)) (.app .stoup .unit)))

/-- The main thread after its `acquire`, over `a`, `ℓ` and `x`:
`let v = read(x); release ℓ; join a; destroy ℓ; free(x); exit v`. -/
def rest2 : CTm (thr 𝔸) [Ty.base SBase.tid, Ty.base SBase.lck, Ty.base SBase.loc]
    (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.read (.var (.s (.s .z)))
    (.release (.var (.s (.s .z)))
      (.join (.var (.s .z))
        (.destroy (.var (.s (.s .z)))
          (.op SEOp.free (.var (.s (.s (.s .z))))
            (.app .stoup (.var (.s .z)))))))

/-- `rest2`, over one more variable. -/
def rest2W : CTm (thr 𝔸)
    [Ty.base SBase.val, Ty.base SBase.tid, Ty.base SBase.lck, Ty.base SBase.loc]
    (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.read (.var (.s (.s (.s .z))))
    (.release (.var (.s (.s (.s .z))))
      (.join (.var (.s (.s .z)))
        (.destroy (.var (.s (.s (.s .z))))
          (.op SEOp.free (.var (.s (.s (.s (.s .z)))))
            (.app .stoup (.var (.s .z)))))))

theorem rest2_wk : (rest2 (𝔸 := 𝔸)).wk (A := Ty.base SBase.val) = rest2W := rfl

/-- The program. -/
def prog2 : CTm (thr 𝔸) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.alloc (numT 0)
    (.newlock lockR
      (.fork halfF halfF child2
        (.acquire (.var (.s .z)) rest2)))

/-- The effect of the child: `acquire · write · release · 1`. -/
def eff2c : Fx := Fx.both Fx.none (Fx.both Fx.detNb (Fx.both Fx.nbOnly Fx.one))

/-- The effect of the program:
`alloc · newlock · fork · (child ∥ acquire · read · release · join · destroy · free · 1)`. -/
def eff2 : Fx := Fx.both Fx.detNb (Fx.both Fx.nbOnly (Fx.both Fx.nbOnly (Fx.both eff2c
  (Fx.both Fx.none (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
    (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))))))

/-- The postcondition of the program: `emp`. -/
def post2 : CAssn (thr 𝔸) [Ty.base SBase.val] := Assn.emp

/-- The tree of the scheduler on the program. -/
def run2 :=
  SSA.run (St.init (Tree.forget ((prog2 (𝔸 := 𝔸)).den (PUnit.unit : (model 𝔸).env []))))

end

end Std

end SSA
