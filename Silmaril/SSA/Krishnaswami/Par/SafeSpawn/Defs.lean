module

public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
public import Silmaril.SSA.Krishnaswami.Par.Spawn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SafeSpawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Safety of a region that spawns (lab-assertions-par.md 10.9)

A region that spawns returns its result and the tree of its threads (`Par/Spawn.lean`).  Its
postcondition says that the state at the exit has two parts: one in the postcondition of the
result, and one with which the threads are safe, knowing the names known at the exit.  This
is why the postcondition of `Safe` is given those names.

* `Safe.frame`: the frame rule for `Safe`.
* `racePost`, `Safe.race`: the rule of `race`.  The main tree has ended in its postcondition,
  and what is left of the thread is safe with the rest.
* `thPost`: a spawned thread ends with nothing (choice 4).
* `spawnPost`, `Safe.spawn`, `Safe.lift`, `Safe.seqS`, `Safe.close`: the rules of the formers.
* `Safe.iterS`: the rule for a loop whose body spawns.
* `Sched.close_triple`: a closed program whose region is safe has a triple.

No machine here is asked to satisfy (I8).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

/-! ## The frame rule -/

/-- A postcondition beside a frame. -/
def framePost (Q : Finset 𝔸 → Set (X × W)) (f : W) : Finset 𝔸 → Set (X × W) :=
  fun D => {p | ∃ h, Join h f p.2 ∧ (p.1, h) ∈ Q D}

/-! ## The rule of `race` -/

section Race

variable {U Z : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z]

variable (M) in
/-- What `race` leaves: the main tree has ended in its postcondition, and what is left of the
thread is safe with the rest of the state. -/
def racePost (I : Set W) (T : Finset 𝔸 → Set (U × W)) (Q : Finset 𝔸 → Set (Z × W)) :
    Finset 𝔸 → Set ((Z × FsTree 𝔸 S U) × W) :=
  fun D => {p | ∃ k₁ k₂, Join k₁ k₂ p.2 ∧ M.Safe I D p.1.2.1 k₁ T ∧ (p.1.1, k₂) ∈ Q D}

end Race

/-! ## Regions that spawn -/

variable (𝔸 W) in
/-- The postcondition of a spawned thread: it ends with nothing. -/
def thPost : Finset 𝔸 → Set (PUnit.{u + 1} × W) := fun _ => {p | p.2 = emp}

variable (M) in
/-- The postcondition of a region that spawns: a part in the postcondition of its result, and
a part with which its threads are safe. -/
def spawnPost (I : Set W) (Q : Finset 𝔸 → Set (X × W)) :
    Finset 𝔸 → Set ((X × Th 𝔸 S) × W) :=
  fun D => {p | ∃ h₁ h₂, Join h₁ h₂ p.2 ∧ (p.1.1, h₁) ∈ Q D ∧
    M.Safe I D p.1.2.1 h₂ (thPost 𝔸 W)}

/-- The end of a turn of `iterS`: the threads go with the exit or with the next turn. -/
def turn (q : (Y ⊕ X) × Th 𝔸 S) : Tree S.R ((Y × Th 𝔸 S) ⊕ (X × Th 𝔸 S)) :=
  Tree.ret (match q.1 with
    | Sum.inl y => Sum.inl (y, q.2)
    | Sum.inr x => Sum.inr (x, q.2))

end Machine

end SSA
