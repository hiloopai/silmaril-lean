module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.Refinement.StopTransfer.Thms
import Silmaril.Proofs.SSA.Refinement.RunOrder

/-!
# Comparing the SC order on valid runs with the no-fault order

Neel Krishnaswami's *ssa-v2*, notes/concurrent/refinement.md §4.13
at `d5ca7124`. His `LeR` (R0) asks for two run triples with
unrestricted return post and the comparison fields `ShowsLeS` and
`ShowsStuckS`. These independent lemmas use the individual fields
in the indexed API and also allow restricted return posts.
-/

public section

namespace SSA.Refinement.RunOrder

open Nom Pool

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A} {p : Part A W F}
  {c d : Tree (thrSigF A F S).R X} {P Q : Finset A → Set (X × Part A W F)}

/-- Any source run triple gives support and excludes every reachable local fault. -/
theorem domain (hc : Pool.ValidRuns M sem P Sp D c p) : NoFault.Domain M sem Sp D c p :=
  Proofs.domain hc

/-- On two run-valid programs the orders agree, even with different return
posts. Neither post needs to grow with the reservation. -/
theorem on_valid (hc : Pool.ValidRuns M sem P Sp D c p) (hd : Pool.ValidRuns M sem Q Sp D d p) :
    (ShowsLeS M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p) ↔ NoFault.LeS M sem Sp D c d p :=
  Proofs.on_valid hc hd

/-- For fixed return and stop posts, only the upper triple is needed.
Take the universal return post and empty stop post to compare programs
whose principal cannot stop. This criterion needs no support law W1. -/
theorem fixed {R : Set (X × Part A W F)} {T : Set (Part A W F)}
    (hd : Pool.ValidRuns M sem (fun _ => R) (fun _ => T) D d p) :
    (Pool.ValidRuns M sem (fun _ => R) (fun _ => T) D c p ∧
      ShowsLeS M sem (fun _ => T) D c d p ∧ ShowsStuckS M sem (fun _ => T) D c d p) ↔
      NoFault.LeS M sem (fun _ => T) D c d p :=
  Proofs.fixed hd

/-- For a name-independent return post and arbitrary indexed stop post,
the lower stop guarantee is exactly the remaining condition under W1. -/
theorem indexed (hw : NomSepAlg.W1 A W) (hp : Outbox.Independent D P)
    (hd : Pool.ValidRuns M sem P Sp D d p) :
    (Pool.ValidRuns M sem P Sp D c p ∧ ShowsLeS M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p) ↔
      NoFault.LeS M sem Sp D c d p ∧ NoFault.Stops M sem Sp D c p :=
  Proofs.indexed hw hp hd

end SSA.Refinement.RunOrder
