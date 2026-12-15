module

public import Silmaril.SSA.MemoryDialects.History.Defs

/-! # A common observation interface and completion at the first race -/

@[expose] public section
namespace Silmaril.SSA.MemoryDialects

variable {V O : Type}

/-- A client can carry extra control results in O. Feasible prefixes need
not themselves return an observable endpoint. -/
structure Observations (V O : Type) where
  feasible : List (Event V) → Prop
  result : List (Event V) → O → Prop

def Observations.Included (M N : Observations V O) : Prop :=
  (∀ es, M.feasible es → N.feasible es) ∧ (∀ es o, M.result es o → N.result es o)

def FirstRace (p : RacePolicy) (pre : List (Event V)) (e : Event V) : Prop :=
  ¬ Race p pre ∧ Race p (pre ++ [e])

/-- The triggering request survives. Its read reply may already be undefined. -/
inductive SameRequest : Event V → Event V → Prop where
  | exact (e) : SameRequest e e
  | read (t a v w) : SameRequest (.cell t a (.read v)) (.cell t a (.read w))

/-- A prefix language admits the request before branching on the returned
load value. No assumption is made about the continuation with a changed reply. -/
def AdmitsRequests (prefixes : List (Event V) → Prop) : Prop :=
  ∀ pre issued shown tail, SameRequest issued shown → prefixes (pre ++ shown :: tail) →
    prefixes (pre ++ [issued])

def Observations.triggers (M : Observations V O) (p : RacePolicy) (es : List (Event V)) : Prop :=
  ∃ pre issued shown rest, es = pre ++ shown :: rest ∧ SameRequest issued shown ∧
    M.feasible (pre ++ [issued]) ∧ FirstRace p pre issued

/-- Preserve replies strictly before UB. From UB on, any suffix and endpoint
are possible. The continuation need not satisfy any of the machine guards. -/
def Observations.completed (M : Observations V O) (p : RacePolicy)
    (es : List (Event V)) (o : O) : Prop :=
  M.result es o ∨ M.triggers p es

variable [DecidableEq V]

def scObs (s : World V) : Observations V (World V) where
  feasible es := ∃ s', (sc V).Path s es s'
  result := (sc V).Path s

def tsoObs (s : World V) : Observations V (World V) where
  feasible es := ∃ b, (tso V).Path s.embed es b
  result es s' := ∃ b, (tso V).Path s.embed es b ∧ b.drained ∧ b.shared = s'

def raObs (s : World V) : Observations V (World V) where
  feasible es := ∃ r, (ra V).Path (History.initial s) es r
  result es s' := ∃ r, (ra V).Path (History.initial s) es r ∧ History.Endpoint r s'

/-- The common full-UB dialect, expressed using SC before the first conflict. -/
def fullUB (s : World V) := (scObs s).completed .conflicts

end Silmaril.SSA.MemoryDialects
