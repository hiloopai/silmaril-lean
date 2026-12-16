module

public import Silmaril.SSA.LocalDivergence.Relay.Hidden.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Hidden

/-!
# Preservation of a hidden name in Neel Krishnaswami's pool calculus

Fresh steps preserve secrecy while their scheduled roots use only visible names.
A named environment preserves secrecy through every move, including collection
from the outbox. See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

variable {X : Type} [Nominal ℤ X] {σ τ : Config X} {t x : ℤ} {D D' B N : Finset ℤ}
  {p g : PartR} {c : Code X}

theorem RootSupported.nodeArg {k : (thrSigF ℤ Formula sig).Kind}
    {v : (thrSigF ℤ Formula sig).Arg k} {κ : (thrSigF ℤ Formula sig).Ret k → Code X}
    (hv : Supports (↑D : Set ℤ) v) : RootSupported D (Tree.node ⟨k, v⟩ κ) :=
  .node fun π hπ => congrArg (ActSig.Act.mk k) (hv π hπ)

namespace Hidden

theorem mono (h : Hidden x D σ) (hD : D ⊆ D') : Hidden x D' σ :=
  Supports.mono h (Finset.coe_subset.mpr (Finset.erase_subset_erase _ hD))

theorem of_supports (h : Supports (↑D : Set ℤ) σ) (hx : x ∉ D) : Hidden x D σ := by
  rw [Hidden, Finset.erase_eq_of_notMem hx]
  exact Proofs.supports_eraseTrees h

theorem id (h : Hidden x D σ) (ht : σ.pool.val t = some (c, p)) : t ∈ D.erase x :=
  (Proofs.hidden_thread h ht).1

theorem part (h : Hidden x D σ) (ht : σ.pool.val t = some (c, p)) : supp p ⊆ D.erase x :=
  (Proofs.hidden_thread h ht).2

theorem setThr (h : Hidden x D σ) (ht : t ∈ D.erase x) (hp : supp p ⊆ D.erase x) :
    Hidden x D (σ.setThr t c p) :=
  Proofs.hidden_setThr h ht hp

/-- The lock table cannot already promise an unbounded credit for this private key. -/
theorem noCredential (h : Hidden x D σ) {ℓ : ℤ} {e : LockE PartR} :
    σ.lk.val ℓ ≠ some (Formula.credential (.inr x), e) :=
  Proofs.hidden_noCredential h

/-- Only the scheduled root has to be public. All continuations and all
other active trees can mention the private key. -/
theorem step (h : Hidden x D σ) (hx : x ∈ D) (hg : supp g ⊆ D.erase x)
    (hs : Step engine sem σ g t B N τ) (hB : Disjoint B D)
    (ht : σ.pool.val t = some (c, p)) (hc : RootSupported (D.erase x) c) :
    Hidden x (D ∪ N) τ :=
  Proofs.hidden_step h hx hg hs hB ht hc

/-- A named environment cannot use a name which occurs only in active
trees and is already reserved by the pool. -/
theorem move {E : Env ℤ World Formula X} [MulAction (FinPerm ℤ) E.Q]
    {q q' : E.Q} {acc : Bool} (h : Hidden x D σ) (hx : x ∈ D)
    (he : E.Named (D.erase x)) (hq : Supports (↑(D.erase x) : Set ℤ) q)
    (hm : (sys engine sem E).move (D, σ, q) acc (D', τ, q')) :
    Hidden x D' τ ∧ E.Named (D'.erase x) ∧ Supports (↑(D'.erase x) : Set ℤ) q' :=
  Proofs.hidden_move h hx he hq hm

end Hidden
end SSA.LocalDivergence.Relay
