module

public import Silmaril.SSA.LocalDivergence.Relay.Challenge.Defs
public import Silmaril.SSA.LocalDivergence.Relay.WorkerEdge.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Challenge

/-!
# A stable bound for the worker's challenges

A worker can record a successor and bound only once. The bound survives
all moves of a named environment and steps by other threads whose actions
respect the worker's privacy until the announcement.

The pool observations are Neel Krishnaswami's. See NOTICES/KrishnaswamiSSA
for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay

open Nom Pool

variable {w : Worker} {o : Option (ℤ × ℕ)} {k k' : Phase} {i cap : ℕ}

theorem Progress.start {b : Bool} : Progress w none (.take (.start b)) := rfl

/-- One extra level covers the worker's reply to every admissible challenge. -/
theorem Progress.within (hp : Progress w o k) (hk : 1 ≤ cap)
    (hb : (o.map (fun p => p.2 + 1)).getD 0 ≤ cap) : Within cap k :=
  Proofs.Challenge.within hp hk hb

namespace Guard

variable {X : Type} [Nominal ℤ X] {E : Env ℤ World Formula X} [MulAction (FinPerm ℤ) E.Q]
  {x s : ℤ} {D D' B N : Finset ℤ} {σ σ' : Config X} {q q' : E.Q} {acc : Bool}
  {p z : PartR} {c : Code X}

theorem step (hg : Guard E x D σ q o) (hx : x ∈ D)
    (hf : FitsAt sem σ (E.part q) z) (hs : Step engine sem σ (E.part q) s B N σ')
    (hB : Disjoint B D) (ht : σ.pool.val s = some (c, p))
    (hc : o = none → RootSupported (D.erase x) c) : Guard E x (D ∪ N) σ' q o :=
  Proofs.Challenge.step hg hx hf hs hB ht hc

theorem move (hg : Guard E x D σ q o) (hx : x ∈ D) (hK : Known E D σ q)
    (hm : (sys engine sem E).move (D, σ, q) acc (D', σ', q')) : Guard E x D' σ' q' o :=
  Proofs.Challenge.move hg hx hK hm

/-- Reading the successor's identifier can set the bound. Once set, both
the identifier and the bound are permanent. -/
theorem worker (hg : Guard E w.key D σ q o) (hK : Known E D σ q)
    (hf : FitsAt sem σ (E.part q) z) (hD : params ⊆ D.erase w.key) (hid : w.id ∈ D.erase w.key)
    (hx : w.key ∈ D) (hp : Progress w o k) (he : WEdge w s k σ B N k' σ')
    (ht : σ.pool.val s = some (work w k, p)) (ho : Owned w i k p)
    (hs : Step engine sem σ (E.part q) s B N σ') (hB : Disjoint B D) :
    ∃ o', (o ≠ none → o' = o) ∧ Guard E w.key (D ∪ N) σ' q o' ∧ Progress w o' k' :=
  Proofs.Challenge.worker hg hK hf hD hid hx hp he ht ho hs hB

end Guard
end SSA.LocalDivergence.Relay
