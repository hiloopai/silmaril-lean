module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.SortedSets

/-- A scalar score read or an ordered vector of score reads in the existing
non-NaN binary64 domain, which identifies the two zeros. -/
inductive ScoreObservation where
  | single (value : Option Score)
  | multiple (values : List (Option Score))
  deriving DecidableEq, Repr

namespace ScoreObservation

def item : Option Score → Reply
  | none => .null
  | some score => .score score

/-- Project into the shared logical reply vocabulary, preserving the typed
score itself. A missing item is a scalar null, including inside an array. -/
def reply : ScoreObservation → Reply
  | .single value => item value
  | .multiple values => .array (values.map item)

end ScoreObservation
end Silmaril.Servers.Redis.Data.SortedSets
