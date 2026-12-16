module

public import Silmaril.SSA.KrishnaswamiRevised.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/ExampleLock.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAxD16 (thrD16 𝔸)}

/-- The formula of the lock, over `x`: `x ↦ −`, with the level `0`. -/
def lockRD16 : FmlInD16 (thrD16 𝔸) [Ty.base SBase.loc] := (BodyInD16.ptAny (.var .z)).fml 0

theorem lockR_assnD16 : (lockRD16 (𝔸 := 𝔸)).assn = liftAD16 (thrD16 𝔸) (ptAnyD16 (.var .z)) :=
  fml_ptAny_assnD16 _ _

theorem lockR_assn₁D16 {A : sigD16.Ty} :
    ((lockRD16 (𝔸 := 𝔸)).wk (A := A)).assn = liftAD16 (thrD16 𝔸) (ptAnyD16 (.var (.s .z))) := by
  rw [assn_wkD16, lockR_assnD16, liftA_wkD16, ptAny_wkD16]

theorem lockR_assn₂D16 {A B : sigD16.Ty} :
    (((lockRD16 (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).assn =
      liftAD16 (thrD16 𝔸) (ptAnyD16 (.var (.s (.s .z)))) := by
  rw [assn_wkD16, lockR_assn₁D16, liftA_wkD16, ptAny_wkD16]

theorem lockR_assn₃D16 {A B C : sigD16.Ty} :
    ((((lockRD16 (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).wk (A := C)).assn =
      liftAD16 (thrD16 𝔸) (ptAnyD16 (.var (.s (.s (.s .z))))) := by
  rw [assn_wkD16, lockR_assn₂D16, liftA_wkD16, ptAny_wkD16]

theorem lockR_assn₄D16 {A B C D : sigD16.Ty} :
    (((((lockRD16 (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).wk (A := C)).wk (A := D)).assn =
      liftAD16 (thrD16 𝔸) (ptAnyD16 (.var (.s (.s (.s (.s .z)))))) := by
  rw [assn_wkD16, lockR_assn₃D16, liftA_wkD16, ptAny_wkD16]

/-- `lock_½(ℓ, x ↦ −)`, over `ℓ` and `x`, with the level `1`: what the child has at its start
and at its end. -/
def halfFD16 : FmlInD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] :=
  ((BodyInD16.ptAny (.var .z)).wk.lock (1 / 2) half_pos' half_le_one (.var .z) 0).fml 1

theorem halfF_assnD16 : (halfFD16 (𝔸 := 𝔸)).assn =
    lockAD16 (1 / 2) half_pos' half_le_one (.var .z) lockRD16.wk :=
  fml_lock_assnD16 _ _ _ _ _ _ _

/-- The child, over `ℓ` and `x`: `acquire ℓ; write(x, 1); release ℓ; exit ()`. -/
def child2D16 : CTmD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] (.arr .unit) .reg :=
  .acquire (.var .z)
    (.op SEOpD16.write (.pair (.var (.s .z)) (numTD16 1))
      (.release (.var (.s .z)) (.app .stoup .unit)))

/-- The main thread after its `acquire`, over `a`, `ℓ` and `x`:
`let v = read(x); release ℓ; join a; destroy ℓ; free(x); exit v`. -/
def rest2D16 : CTmD16 (thrD16 𝔸) [Ty.base SBase.tid, Ty.base SBase.lck, Ty.base SBase.loc]
    (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var (.s (.s .z)))
    (.release (.var (.s (.s .z)))
      (.join (.var (.s .z))
        (.destroy (.var (.s (.s .z)))
          (.op SEOpD16.free (.var (.s (.s (.s .z))))
            (.app .stoup (.var (.s .z)))))))

/-- `rest2`, over one more variable. -/
def rest2WD16 : CTmD16 (thrD16 𝔸)
    [Ty.base SBase.val, Ty.base SBase.tid, Ty.base SBase.lck, Ty.base SBase.loc]
    (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var (.s (.s (.s .z))))
    (.release (.var (.s (.s (.s .z))))
      (.join (.var (.s (.s .z)))
        (.destroy (.var (.s (.s (.s .z))))
          (.op SEOpD16.free (.var (.s (.s (.s (.s .z)))))
            (.app .stoup (.var (.s .z)))))))

theorem rest2_wkD16 : (rest2D16 (𝔸 := 𝔸)).wk (A := Ty.base SBase.val) = rest2WD16 := rfl

/-- The program. -/
def prog2D16 : CTmD16 (thrD16 𝔸) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 0)
    (.newlock lockRD16
      (.fork halfFD16 halfFD16 child2D16
        (.acquire (.var (.s .z)) rest2D16)))

/-- The effect of the child: `acquire · write · release · 1`. -/
def eff2cD16 : SFx := SFx.both SFx.none (SFx.both SFx.detNb (SFx.both SFx.nbOnly SFx.one))

/-- The effect of the program:
`alloc · newlock · fork · (child ∥ acquire · read · release · join · destroy · free · 1)`. -/
def eff2D16 : SFx := SFx.both SFx.detNb (SFx.both SFx.nbOnly (SFx.both SFx.nbOnly (SFx.both eff2cD16
  (SFx.both SFx.none (SFx.both SFx.one (SFx.both SFx.nbOnly (SFx.both SFx.none
    (SFx.both SFx.nbOnly (SFx.both SFx.detNb SFx.one)))))))))

/-- The postcondition of the program: `emp`. -/
def post2D16 : CAssnD16 (thrD16 𝔸) [Ty.base SBase.val] := AssnD16.emp

/-- The tree of the scheduler on the program. -/
def run2D16 :=
  SSA.run (St.init (Tree.forget ((prog2D16 (𝔸 := 𝔸)).den (PUnit.unit : (modelD16 𝔸).env []))))

end

end Std

end SSA
