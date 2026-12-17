module

public import Silmaril.SSA.LoopConversion.Reset.Defs

import Silmaril.Proofs.SSA.LoopConversion.Reset

/-! Removing stores in threaded loops, using two effectful conversions. -/

public section
namespace SSA.Designated.SC.Std.PrivateStore

open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

/-- The actual standard instruction followed by a return of its address. -/
theorem put_den (n : ℕ) (γ : (model A).env []) (l : A) :
    (put (A := A) n).den γ l = Tree.thrF (Store.write l (.num n) l) :=
  Proofs.put_den n γ l

/-- Projecting to the model gives the same single write. -/
theorem put_base (n : ℕ) (γ : (model A).env []) (l : A) :
    Labels.base (put n) γ l = Store.write l (.num n) l :=
  Proofs.put_base n γ l

/-- The label is totally valid beside every compatible frame. -/
theorem put_total (i j : ℕ) : CValidLabT (holds (A := A) j) (put j) (holds i) :=
  Proofs.put_total i j

/-- The label has no thread former and preserves frame compatibility. -/
theorem put_private (n : ℕ) : Labels.Private (put (A := A) n) :=
  Proofs.put_private n

/-- The write has exactly one outcome at every admitted entry. -/
theorem put_single (i j : ℕ) : Labels.Single (holds (A := A) i) (put j) :=
  Proofs.put_single i j

/-- The two writes are invisible as a pair, including to moving observers. -/
theorem undo (i j : ℕ) :
    CEqLab (PoolOrders.SC.Std.poolEq A) (holds i) ((put j).ssubst (put i)) .stoup (holds i) :=
  Proofs.undo i j

/-- There is no pure, even partially valid change between distinct stored numbers. -/
theorem no_pure {i j : ℕ} (hne : i ≠ j) (p : Label (A := A) loc loc) (pure : p.Pure) :
    ¬ CValidLab (holds j) p (holds i) :=
  Proofs.no_pure hne p pure

variable {l k : sigD16.LTy} {L : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
  {e : Label (A := A) l k} {t : Label (A := A) (.prod k loc) loc}

/-- Any valid threaded body can run with a different stored number between
rounds. Remove the stores at entry and feedback and the resets before the
body. No one-round comparison or bound on the number of rounds is needed. -/
theorem remove_writes (i j : ℕ) (ve : CValidLab L e K) (vt : CValidLab (.prod K (holds i)) t (holds i)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t)
      ((put j).ssubst (.fix e (((put i).ssubst t).ssubst (Labels.edge (put j))))) (holds i) :=
  Labels.wrap equivariantD16 Heap.w1 ve vt (put_total i j).forget (put_total j i).forget (undo i j)

end
end SSA.Designated.SC.Std.PrivateStore
