module

public import Silmaril.SSA.MixedSafety.Counter.Defs
public import Silmaril.SSA.MixedSafety.After.Thms
public import Silmaril.SSA.MixedSafety.Heap.Thms
import Silmaril.Proofs.SSA.MixedSafety.Counter

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.RAV.Atomic.Counting
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {l : 𝔸} {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {D : Finset 𝔸} {v : Val 𝔸}

/-- A real heap lookup, including absence. Cells do not affect it. -/
theorem lookup_read (l : 𝔸) (w : State 𝔸 (IFam 𝔸)) : read (lookup l) w = w.1.val l :=
  Proofs.SSA.MixedSafety.lookup_read l w

/-- Frame the entire initial memory through the released counter, then
read the entry at l and keep that frame in the paired postcondition. -/
theorem countRead_safe (hv : (RAV.erase m).val l = some v)
    (hl : l ∈ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    ASafeG (sorts 𝔸) isem iapp (countPost m v) (fun _ => ∅) D V (countRead l) (wholeOf m) :=
  Proofs.SSA.MixedSafety.countRead_safe hv hl hV

theorem countRead_not_faults (hv : (RAV.erase m).val l = some v) (V : RA.View 𝔸) :
    ¬ RPoolFaults (pool 𝔸 (IFam 𝔸) (sorts 𝔸))
      (St.init (Tree.forget (countRead l)), Views.init V) m :=
  Proofs.SSA.MixedSafety.countRead_not_faults hv V

/-- Numbers are fixed by renaming. Every exit returns the original
number in the second component, and a number from the counter. -/
theorem countRead_exits {k : ℕ} {N : Finset 𝔸} {x : Val 𝔸 × Val 𝔸}
    (hv : (RAV.erase m).val l = some (Val.num k))
    (hx : RPoolExitsV (pool 𝔸 (IFam 𝔸) (sorts 𝔸))
      (St.init (Tree.forget (countRead l)), Views.init V) m N x V' m') :
    ∃ n, x = (Val.num n, Val.num k) :=
  Proofs.SSA.MixedSafety.countRead_exits hv hx

end Silmaril.SSA.MixedSafety
