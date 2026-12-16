module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Thms

/-!
# Renaming relay control states

These actions leave the phase and the level of each worker unchanged.
They extend the finite permutations in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay

open Nom

def Worker.rename (π : FinPerm ℤ) (w : Worker) : Worker :=
  ⟨π w.id, π w.key, π • w.credit⟩

instance : MulAction (FinPerm ℤ) Worker where
  smul := Worker.rename
  one_smul w := by
    change Worker.rename 1 w = w
    simp [Worker.rename]
  mul_smul π ρ w := by
    change Worker.rename (π * ρ) w = Worker.rename π (Worker.rename ρ w)
    simp [Worker.rename, mul_smul]

def Task.rename (π : FinPerm ℤ) : Task → Task
  | .start root => .start root
  | .awaitKey => .awaitKey
  | .awaitId a => .awaitId (π a)
  | .check a y n => .check (π a) (π y) n

instance : MulAction (FinPerm ℤ) Task where
  smul := Task.rename
  one_smul t := by cases t <;> rfl
  mul_smul π ρ t := by cases t <;> rfl

def Phase.rename (π : FinPerm ℤ) : Phase → Phase
  | .take a => .take (π • a)
  | .look a => .look (π • a)
  | .make a n t => .make (π a) n (π • t)
  | .collect a n t l => .collect (π a) n (π • t) (π l)
  | .write m t => .write (π • m) (π • t)
  | .give m t => .give (π • m) (π • t)
  | .blocked => .blocked

instance : MulAction (FinPerm ℤ) Phase where
  smul := Phase.rename
  one_smul p := by
    change Phase.rename 1 p = p
    cases p <;> simp [Phase.rename]
  mul_smul π ρ p := by
    change Phase.rename (π * ρ) p = Phase.rename π (Phase.rename ρ p)
    cases p <;> simp [Phase.rename, mul_smul]

def Parent.rename (π : FinPerm ℤ) : Parent → Parent
  | .pick a b => .pick (π • a) (π • b)
  | .mint a x c => .mint (π • a) (π x) (π • c)
  | .fork a w => .fork (π • a) (π • w)
  | .take a x => .take (π • a) (π x)
  | .look a x => .look (π • a) (π x)
  | .give a x => .give (π • a) (π x)
  | .finish a x => .finish (π • a) (π x)
  | .blocked => .blocked

instance : MulAction (FinPerm ℤ) Parent where
  smul := Parent.rename
  one_smul p := by
    change Parent.rename 1 p = p
    cases p <;> simp [Parent.rename]
  mul_smul π ρ p := by
    change Parent.rename (π * ρ) p = Parent.rename π (Parent.rename ρ p)
    cases p <;> simp [Parent.rename, mul_smul]

end SSA.LocalDivergence.Relay
