module

public import Silmaril.SSA.KrishnaswamiValidity.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ExampleLock.lean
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

/-- The formula of the lock, over `x`: `x ↦ −`, with the level `0`. -/
def lockR : FmlIn (thr 𝔸) [Ty.base SBase.loc] := (BodyIn.ptAny (.var .z)).fml 0

theorem lockR_assn : (lockR (𝔸 := 𝔸)).assn = liftA (thr 𝔸) (ptAny (.var .z)) :=
  fml_ptAny_assn _ _

theorem lockR_assn₁ {A : sigD16.Ty} :
    ((lockR (𝔸 := 𝔸)).wk (A := A)).assn = liftA (thr 𝔸) (ptAny (.var (.s .z))) := by
  rw [Ref.assn_wk, lockR_assn, Ref.liftA_wk, ptAny_wk]

theorem lockR_assn₂ {A B : sigD16.Ty} :
    (((lockR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).assn =
      liftA (thr 𝔸) (ptAny (.var (.s (.s .z)))) := by
  rw [Ref.assn_wk, lockR_assn₁, Ref.liftA_wk, ptAny_wk]

theorem lockR_assn₃ {A B C : sigD16.Ty} :
    ((((lockR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).wk (A := C)).assn =
      liftA (thr 𝔸) (ptAny (.var (.s (.s (.s .z))))) := by
  rw [Ref.assn_wk, lockR_assn₂, Ref.liftA_wk, ptAny_wk]

theorem lockR_assn₄ {A B C D : sigD16.Ty} :
    (((((lockR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).wk (A := C)).wk (A := D)).assn =
      liftA (thr 𝔸) (ptAny (.var (.s (.s (.s (.s .z)))))) := by
  rw [Ref.assn_wk, lockR_assn₃, Ref.liftA_wk, ptAny_wk]

/-- `lock_½(ℓ, x ↦ −)`, over `ℓ` and `x`, with the level `1`: what the child has at its start
and at its end. -/
def halfF : FmlIn (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] :=
  ((BodyIn.ptAny (.var .z)).wk.lock (1 / 2) half_pos' half_le_one (.var .z) 0).fml 1

theorem halfF_assn : (halfF (𝔸 := 𝔸)).assn =
    lockA (1 / 2) half_pos' half_le_one (.var .z) lockR.wk :=
  fml_lock_assn _ _ _ _ _ _ _

/-- The child, over `ℓ` and `x`: `acquire ℓ; write(x, 1); release ℓ; exit ()`. -/
def child2 : CTm (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z)
    (.op SEOpD16.write (.pair (.var (.s .z)) (numTD16 1))
      (.release (.var (.s .z)) (.app .stoup .unit)))

/-- The main thread after its `acquire`, over `a`, `ℓ` and `x`:
`let v = read(x); release ℓ; join a; destroy ℓ; free(x); exit v`. -/
def rest2 : CTm (thr 𝔸) [Ty.base SBase.tid, Ty.base SBase.lck, Ty.base SBase.loc] (Comp.all9BA _)
    (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var (.s (.s .z)))
    (.release (.var (.s (.s .z)))
      (.join (.var (.s .z))
        (.destroy (.var (.s (.s .z)))
          (.op SEOpD16.free (.var (.s (.s (.s .z))))
            (.app .stoup (.var (.s .z)))))))

/-- `rest2`, over one more variable, which is a ghost variable: the value of the cell, which the
rule `∃` gives.  Its text is that of `rest2`. -/
def rest2W : CTm (thr 𝔸)
    [Ty.base SBase.val, Ty.base SBase.tid, Ty.base SBase.lck, Ty.base SBase.loc]
    (Comp.g (Comp.all9BA _)) (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var (.s (.s .z)))
    (.release (.var (.s (.s .z)))
      (.join (.var (.s .z))
        (.destroy (.var (.s (.s .z)))
          (.op SEOpD16.free (.var (.s (.s (.s .z))))
            (.app .stoup (.var (.s .z)))))))

theorem rest2_wkG : (rest2 (𝔸 := 𝔸)).wkG (A := Ty.base SBase.val) = rest2W := rfl

/-- The program. -/
def prog2 : CTm (thr 𝔸) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 0)
    (.newlock lockR
      (.fork halfF halfF child2
        (.acquire (.var (.s .z)) rest2)))

/-- The postcondition of the program: `emp`. -/
def post2 : CAssn (thr 𝔸) [Ty.base SBase.val] := Assn.emp

/-- The tree of the scheduler on the program. -/
def run2 :=
  SSA.run (St.init (Tree.forget ((prog2 (𝔸 := 𝔸)).den (PUnit.unit : (model 𝔸).env []))))

end

end SC.Std

end SSA.Designated
