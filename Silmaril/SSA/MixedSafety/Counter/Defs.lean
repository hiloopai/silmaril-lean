module

public import Silmaril.SSA.MixedSafety.After.Defs
public import Silmaril.SSA.MixedSafety.Heap.Defs
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.InstCounter.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! Neel Krishnaswami's countUse and points-to family. This client
adds a ghost read after the atomic counter computation. -/

@[expose] public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.RAV SSA.Nom SSA.RAV.Atomic.Counting
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Preserve the reply sorts of the released standard model. -/
abbrev sorts (𝔸 : Type) := Ref.TyDen (Std.base 𝔸)

noncomputable def lookup (l : 𝔸) : Fam 𝔸 (Val 𝔸) (State 𝔸 (IFam 𝔸)) :=
  liftHeap (Cells 𝔸 (IFam 𝔸)) (Std.ptValF l)

/-- The second result comes from the ghost step. -/
noncomputable def countRead (l : 𝔸) :
    SSA.Tree (thrSigF 𝔸 (IFml 𝔸) (signature 𝔸 (IFam 𝔸) (sorts 𝔸))).R (Val 𝔸 × Val 𝔸) :=
  readAfter (sorts 𝔸) (.base .val) (lookup l) (Atomic.countUse (IFml 𝔸))

/-- The original frame is still part of the return resource. -/
def countPost (m : Mem 𝔸) (v : Val 𝔸) : RPostQ 𝔸 (Atomic.CMem 𝔸 (IFam 𝔸)) (IFml 𝔸)
    (Val 𝔸 × Val 𝔸) :=
  framePostR (fun _ => {y | ∃ n, y.1 = (Val.num n, v)}) (wholeOf m)

end Silmaril.SSA.MixedSafety
