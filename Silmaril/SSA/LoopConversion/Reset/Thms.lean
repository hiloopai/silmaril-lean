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

/-- Ownership of the address suffices for total validity, including on a stored pointer. -/
theorem put_owned {M : LTyR (thr A).parts [] loc} (j : ℕ)
    (hm : HasCell M) : CValidLabT (holds j) (put j) M :=
  Proofs.put_owned j hm

/-- Two writes restoring the owned value compare with a return on all five tests.
The intermediate value may contain a name known to the observer. -/
theorem write_restore {w : Heap A} {l : A} {D : Finset A} {i : Val A} (j : Val A) (hj : supp j ⊆ D)
    (val : w.val l = some i) (hx : supp (𝔸 := A) l ⊆ D) (hw : supp (𝔸 := A) w ⊆ D)
    (τ : Tok A (thr A).Fml) :
    Pool.EquivRet (model A).Mt (thr A).sem D (Tree.thrF (Tree.bind (Store.write l j l) fun a => Store.write a i a))
      (Tree.ret l) (w, τ) :=
  Proofs.write_restore j hj val hx hw τ

/-- The label is totally valid beside every compatible frame. -/
theorem put_total (i j : ℕ) : CValidLabT (holds (A := A) j) (put j) (holds i) :=
  Proofs.put_total i j

/-- The label has no thread former and preserves frame compatibility. -/
theorem put_private (n : ℕ) : Labels.Private (put (A := A) n) :=
  Proofs.put_private n

/-- The write has exactly one outcome at every admitted entry. -/
theorem put_single (i j : ℕ) : Labels.Single (holds (A := A) i) (put j) :=
  Proofs.put_single i j

/-- One outcome includes both the address and the updated heap for an arbitrary old value. -/
theorem put_owned_single {M : LTyR (thr A).parts [] loc} (j : ℕ) (hm : HasCell M) :
    Labels.Single M (put j) := by
  rintro γ l w ⟨τ, o, h⟩
  rw [put_base]
  exact Store.write_one (hm γ l ((w, τ), o) h)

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
