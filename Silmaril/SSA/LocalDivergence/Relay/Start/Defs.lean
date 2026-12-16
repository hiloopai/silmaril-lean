module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms

/-!
# Initial state of the relay in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open Pool SepAlg
open scoped ProdAlg

def initial : Entry := ((0, seed), seed)

/-- The environment has no resources and cannot move. -/
abbrev still : Pool.Env ℤ World Formula Unit := Pool.Env.still Unit emp

def startTbl : Tbl ℤ World Formula :=
  Tbl.nil.lkIns wire (.channel, .free (payload .idle))

/-- The only thread owns the entire share of the free channel lock. -/
def start (c : Code Unit) : Config Unit :=
  Cfg.one startTbl seed c (handling wire 0 false) none

end SSA.LocalDivergence.Relay
