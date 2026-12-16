module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs

/-!
# A projected parent after a fork

The worker retains the private key. Projection leaves the parent with only
the level and the first credential id. The table and resource transitions
are from Neel Krishnaswami's pool calculus. See NOTICES/KrishnaswamiSSA
for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay

open Nom Pool

inductive Tail where
  | take
  | look
  | give
  | finish
  | blocked
  deriving DecidableEq

/-- The return value after unlocking is the advanced tag. -/
noncomputable def tailCode (a : Tag) (l : Tail) : Code (Unit ⊕ Tag) :=
  let finish := Tree.ret (.inr (advance a))
  let give := release finish
  let look := readMsg fun m => if accepts a m then give else blocked
  match l with
  | .take => acquire wire look
  | .look => look
  | .give => give
  | .finish => finish
  | .blocked => blocked

/-- A parent that has returned is absent from the active pool. -/
def TailAt (σ : Config (Unit ⊕ Tag)) (t : ℤ) (a : Tag) : Option Tail → Prop
  | some l => ∃ p, σ.pool.val t = some (tailCode a l, p)
  | none => σ.pool.val t = none

/-- Steps of the projected parent. Returning moves its part into the outbox. -/
inductive TailEdge (t : ℤ) (a : Tag) :
    Tail → Config (Unit ⊕ Tag) → Finset ℤ → Finset ℤ → Option Tail → Config (Unit ⊕ Tag) → Prop
  | take {σ : Config (Unit ⊕ Tag)} {p r p' : PartR} {T' : Tbl ℤ World Formula} :
      σ.pool.val t = some (tailCode a .take, p) →
      TAct sem σ.toTbl p (.acquire wire r) T' p' →
      TailEdge t a .take σ ∅ (supp r) (some .look) ((σ.withTbl T').setThr t (tailCode a .look) p')
  | look {σ : Config (Unit ⊕ Tag)} {p : PartR} {m : Msg} :
      σ.pool.val t = some (tailCode a .look, p) → p.1 = some ⟨m⟩ →
      TailEdge t a .look σ ∅ (supp m) (some (if accepts a m then .give else .blocked))
        (σ.setThr t (tailCode a (if accepts a m then .give else .blocked)) p)
  | give {σ : Config (Unit ⊕ Tag)} {p r p' : PartR} {T' : Tbl ℤ World Formula} :
      σ.pool.val t = some (tailCode a .give, p) →
      TAct sem σ.toTbl p (.release wire r) T' p' →
      TailEdge t a .give σ ∅ ∅ (some .finish) ((σ.withTbl T').setThr t (tailCode a .finish) p')
  | finish {σ : Config (Unit ⊕ Tag)} {p : PartR} :
      σ.pool.val t = some (tailCode a .finish, p) →
      TailEdge t a .finish σ ∅ ∅ none ((σ.dropThr t).putOut t (.inr (advance a)) p)

end SSA.LocalDivergence.Relay
