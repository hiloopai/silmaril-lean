module

public import Silmaril.SSA.PoolNames.Defs
import Silmaril.Proofs.SSA.PoolNames.Twice

/-! New witnesses for the bound-name qualification of Neel Krishnaswami's K2.
See the [comparison and clients](../../../docs/projects/compilers/ssa-pool-names.md). -/

@[expose] public section
namespace SSA.PoolNames

open Nom Machine
universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {w v : W} {B : Finset 𝔸} {x : 𝔸} {L : FMap 𝔸 LockSt}

/-- The unused lock is the only name in the configuration's scheduler state. -/
theorem unused_support (a : 𝔸) : supp (𝔸 := 𝔸) (unused 𝔸 S a) = {a} :=
  Proofs.unused_support a

/-- All names in the lock table disappear from the support needed by the run tree. -/
theorem run_support : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (run (pool 𝔸 S L)) :=
  Proofs.run_support

/-- Exact scheduler exits of the one-allocation thread. -/
theorem scheduler_iff :
    M.withSched.Exits (run (pool 𝔸 S L)) w B x v ↔ B = {x} ∧ v = w ∧ x ∉ supp w :=
  Proofs.scheduler_iff

/-- The pool additionally excludes every existing lock key. -/
theorem pool_iff :
    PoolExits M (pool 𝔸 S L) w B x v ↔ B = {x} ∧ v = w ∧ x ∉ supp w ∧ x ∉ L.dom :=
  Proofs.pool_iff

/-- For this thread, literal adequacy holds exactly when all lock keys are already
among the names of the machine state. -/
theorem literal_iff (M : Machine 𝔸 S W) (L : FMap 𝔸 LockSt) (w : W) :
    (∀ B x v, M.withSched.Exits (run (pool 𝔸 S L)) w B x v →
      PoolExits M (pool 𝔸 S L) w B x v) ↔ L.dom ⊆ supp w :=
  Proofs.literal_iff M L w

/-- The negative assertion in Thread/Pool. The scheduler binds and returns the
name of an unused lock. The pool cannot reproduce that literal exit. -/
theorem collision (M : Machine 𝔸 S W) (h : x ∉ supp w) :
    M.withSched.Exits (run (unused 𝔸 S x)) w {x} x w ∧
      ¬ PoolExits M (unused 𝔸 S x) w {x} x w :=
  Proofs.collision M h

/-- Apply K2 to the conflicting exit. The pool must return a different name,
but the restricted result is equal and the final machine state is identical. -/
theorem renamed (e : M.Equivariant) (h : x ∉ supp w) :
    ∃ y, y ≠ x ∧ y ∉ supp w ∧ PoolExits M (unused 𝔸 S x) w {y} y w ∧
      Res.mk {x} (x, w) = Res.mk {y} (y, w) :=
  Proofs.renamed e h

/-- The witness configuration is reachable by one pool step from an empty table. -/
theorem first (M : Machine 𝔸 S W) (h : x ∉ supp w) :
    PoolStep M (twice 𝔸 S) w {x} (unused 𝔸 S x) w :=
  Proofs.first M h

/-- The pool binds two distinct names when started at the first allocation. -/
theorem pool_card (h : PoolExits M (twice 𝔸 S) w B x v) : B.card = 2 :=
  Proofs.pool_card h

/-- A scheduler exit can bind the same literal name in both rounds.
The union of the two singleton binder sets has size one. -/
theorem initial_collision (M : Machine 𝔸 S W) (h : x ∉ supp w) :
    M.withSched.Exits (run (twice 𝔸 S)) w {x} x w ∧
      ¬ PoolExits M (twice 𝔸 S) w {x} x w :=
  Proofs.initial_collision M h

end SSA.PoolNames
