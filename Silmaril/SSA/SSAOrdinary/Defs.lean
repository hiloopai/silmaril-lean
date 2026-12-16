module

public import Silmaril.SSA.SSANesting.Finite.Typed.Thms

/-!
# Computing dominance in Neel Krishnaswami's ordinary SSA

New finite tests for `notes/ssa.md` §3.5. See `NOTICES/KrishnaswamiSSA`.
A query propagates backwards from its target and stops at one forbidden
node. This reuses the finite liveness algorithm from SSANesting.
-/

@[expose] public section

namespace SSA.Ord.Flow

variable {B X Y : Type} (F : Flow B X Y)

/-- Name `some p` is killed at node `p`. The name `none` is never killed. -/
def pathQuery (t : Option B) : Flow B (Option (Option B)) Y where
  use n := { _q | n = t }
  bound n := { q | q = some n }
  inp := ∅
  jump := F.jump
  exit := F.exit
  lab := F.lab
  bound_disj := fun a b => Option.some.inj (a.symm.trans b)
  inp_disj := fun h => False.elim h
  lab_inj := F.lab_inj
  lab_exit := F.lab_exit

variable [Fintype B] [DecidableEq B] [∀ n y, Decidable (y ∈ F.jump n)]

/-- Can main reach `t`, avoiding the forbidden node if supplied? -/
def canReach (t : Option B) (avoid : Option (Option B)) : Bool :=
  letI : ∀ n q, Decidable (q ∈ (F.pathQuery t).use n) := fun n _ => inferInstanceAs (Decidable (n = t))
  letI : ∀ n q, Decidable (q ∈ (F.pathQuery t).bound n) := fun n q =>
    inferInstanceAs (Decidable (q = some n))
  letI : ∀ n y, Decidable (y ∈ (F.pathQuery t).jump n) := fun n y =>
    inferInstanceAs (Decidable (y ∈ F.jump n))
  decide (none ∈ (F.pathQuery t).liveBlocks avoid)

/-- All-path dominance, including the vacuous case of an unreachable target. -/
def dominates (p t : Option B) : Bool := !(F.canReach t (some p))

/-- Search only for reachable targets. `some none` denotes main. -/
def findIdom (blocks : List B) (b : B) : Option (Option B) :=
  if F.canReach (some b) none then
    (none :: blocks.map some).find? fun p =>
      decide (F.dominates p (some b) = true ∧ p ≠ some b ∧
        ∀ q, F.dominates q (some b) = true → q ≠ some b → F.dominates q p = true)
  else none

end SSA.Ord.Flow

namespace SSA.Ord.Iface

open scoped NestingCheck

variable {S : Sig} {Γ L : Ctx S} (P : Iface S Γ L)

/-- Immediate dominator of a reachable label in the declared graph. -/
def findIdom (b : Lab P.N) : Option P.Node :=
  P.flow.findIdom (NestingCheck.labels P.N) b

/-- Test the reachability premise and the strict-dominator condition for
every assumed variable. Use exact jump and variable interfaces for syntax. -/
def checkDominance : Bool :=
  decide ((∀ b, P.flow.canReach (some b) none = true) ∧
    ∀ n x, x ∈ P.flow.use n → x ∈ P.flow.inp ∨
      ∃ p, (P.flow.dominates p n = true ∧ p ≠ n) ∧ x ∈ P.flow.bound p)

end SSA.Ord.Iface
