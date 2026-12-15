module

public import Silmaril.SSA.IndexedProducts.Sequencing
import Silmaril.Proofs.SSA.IndexedProducts.Effects

/-! # Ordered effectful products and case analysis -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

universe u v
variable {M : Type u → Type v} [Monad M] [LawfulMonad M]
  {n : Nat} {A : Fin n → Type u} {R : Type u}

/-- Binary packing agrees in every monadic continuation, without commutativity. -/
theorem sequence_bind (t : ∀ i, M (A i)) (k : BProd A → M R) :
    (sequence t >>= fun x => k (prodEquiv A x)) = (sequenceBinary t >>= k) :=
  Silmaril.Proofs.SSA.IndexedProducts.sequence_bind t k

/-- A case runs the scrutinee once and continues in precisely the selected branch. -/
theorem bind_casesOn (t : M (Variant A)) (k : ∀ i, A i → M R) :
    ((t >>= fun y => pure (sumEquiv A y)) >>= casesOn k) =
      (t >>= fun y => k y.1 y.2) := by
  simp only [bind_assoc, pure_bind]
  exact congrArg (t >>= ·) (funext fun y => casesOn_inject k y.1 y.2)

/-- Record the order of evaluation while returning indistinguishable values. -/
def recordField (i : Fin 2) : StateM (List Nat) Unit :=
  fun log => ((), log ++ [i.val])

theorem swap_changes_trace :
    ((sequenceBinary recordField).run []).2 ≠
      ((sequenceBinary (fun i => recordField i.rev)).run []).2 := by
  change [0, 1] ≠ [1, 0]
  decide

end Silmaril.SSA.IndexedProducts
