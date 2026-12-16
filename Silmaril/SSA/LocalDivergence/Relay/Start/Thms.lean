module

public import Silmaril.SSA.LocalDivergence.Relay.Start.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Support.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Start

/-!
# Initial resources and names

The initial pool satisfies the side conditions of Neel Krishnaswami's
one-thread observations. See NOTICES/KrishnaswamiSSA for attribution
and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool
open scoped ProdAlg

theorem startOk : Pool.Start still params startTbl seed (handling wire 0 false) none () :=
  Proofs.startOk

/-- Allocating a free channel around the idle message gives the initial split. -/
theorem startFits (c : Code Unit) : Fits sem (start c) (still.part ()) :=
  Proofs.startFits c

theorem supports_initial : Supports (↑params : Set ℤ) initial := by
  intro π hπ
  simp [initial, hπ seed (by simp [params])]

theorem supports_project_initial : Supports (↑params : Set ℤ) (project initial) :=
  supports_project.apply_of le_rfl supports_initial

theorem knownS : Known still params (start (Tree.dagger source initial)) () :=
  startOk.known (supports_source.dagger.apply_of le_rfl supports_initial)

theorem knownT : Known still params (start (Tree.dagger target (project initial))) () :=
  startOk.known (supports_target.dagger.apply_of le_rfl supports_project_initial)

end SSA.LocalDivergence.Relay
