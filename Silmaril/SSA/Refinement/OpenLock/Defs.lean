module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Refinement.Observations.Defs
import Mathlib.Tactic.NormNum

/-!
# Named open pools with shared locks

Independent development of Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §§4.1, 4.3, 4.9 (G4),
revision `a2ebf544f396e3308a97fe978015623e04822480`.
-/

@[expose] public section

namespace SSA.Refinement.OpenLock

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A]

/-- Build the lock maps on exactly the finite set of keys. -/
def onKeys {B : Type u} (K : Finset A) (f : A → B) : FMap A B :=
  ⟨K, fun a => if a ∈ K then some (f a) else none, fun a => by simp⟩

def half (held : Bool) (R : F) : LCell F := ⟨1 / 2, held, R, by norm_num, by norm_num⟩

variable [Infinite A] [NomSepAlg A W] [Nominal A F]

/-- A half share at every lock in K. This participant holds the
locks in H. There are no handles, run tokens or data. -/
def shares (W : Type u) [NomSepAlg A W] (K H : Finset A) (R : F) : Part A W F :=
  (emp, FMap.empty, onKeys K fun a => half (decide (a ∈ H)) R, FMap.empty)

/-- Every free lock keeps the empty resource. No thread table entries. -/
def table (W : Type u) [NomSepAlg A W] (K H : Finset A) (R : F) : Tbl A W F :=
  ⟨onKeys K fun a => (R, if a ∈ H then .held else .free emp), FMap.empty⟩

/-- The environment offers one unmarked acquisition of ℓ with empty
protected resource. The system must still validate it against the table.
At the second endpoint the environment offers no moves. -/
def contender (X : Type u) (ℓ : A) (g g' : Part A W F) : Pool.Env A W F X where
  Q := ULift.{u} Bool
  part q := if q.down then g' else g
  move q B N l mark q' := q = ⟨false⟩ ∧ q' = ⟨true⟩ ∧ B = ∅ ∧ N = ∅ ∧
    l = .node (.acquire ℓ emp) ∧ mark = false

instance (ℓ : A) (g g' : Part A W F) : MulAction (FinPerm A) (contender X ℓ g g').Q where
  smul _ q := q
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Initially the environment holds m and offers to acquire ℓ. -/
abbrev rival (W X : Type u) [NomSepAlg A W] (ℓ m : A) (R : F) :=
  contender X ℓ (shares W {ℓ, m} {m} R) (shares W {ℓ, m} {ℓ, m} R)

variable {S : ActSig.{u}}

/-- The two acquisitions of G4, allowing an arbitrary continuation. -/
noncomputable def pair (ℓ m : A) (r : Tree (thrSigF A F S).R X) :=
  acquireN ℓ (acquireN m r)

/-- Every lock in H is initially held by the environment. -/
abbrev startCfg (W : Type u) [NomSepAlg A W] (K H : Finset A) (R : F) (t : A)
    (c : Tree (thrSigF A F S).R X) : Cfg A S W F X :=
  Cfg.one (table W K H R) t c (shares W K ∅ R) none

/-- The N1 test gives the other half, held, to an environment with no moves. -/
abbrev holder (W X : Type u) [NomSepAlg A W] (ℓ : A) (R : F) :=
  Pool.Env.still X (shares W {ℓ} {ℓ} R)

variable [∀ k, Nominal A (S.Ret k)]

/-- The §4.1 observation, specialized from the public endpoint tests. -/
abbrev StuckAt (M : Machine A S W) (sem : F → Set (Part A W F)) :=
  Observations.At (X := X) M sem Observations.dead

end SSA.Refinement.OpenLock
