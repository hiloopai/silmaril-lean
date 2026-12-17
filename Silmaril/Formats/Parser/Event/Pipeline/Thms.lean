module

public import Silmaril.Formats.Parser.Event.Pipeline.Defs
public import Silmaril.Formats.Parser.Event.Incremental.Thms
import Silmaril.Proofs.Formats.Parser.Event.Pipeline

/-! # Incremental and batch composition give the same observations -/

public section

namespace Silmaril.Formats.Parser.Event.Machine

variable {S I T R O X Y : Type _} (u : Machine S I T X) (d : Machine R T O Y)

/-- At any boundary, including a failure, the live states or tagged error
and all output agree with one batch delivery of the upstream prefix. -/
theorem pipe_feed (s : S) (r : R) (xs : List I) :
    (u.pipe d).feed (.ok (s, r)) xs = d.deliver r (u.feed (.ok s) xs) :=
  Proofs.Formats.Parser.Event.pipe_feed u d s r xs

/-- The complete batch includes upstream EOF emissions. A downstream error
on committed symbols takes precedence. No downstream EOF follows an error. -/
theorem pipe_run (xs : List I) :
    (u.pipe d).run xs = d.deliverFinal d.init (u.run xs) :=
  Proofs.Formats.Parser.Event.pipe_run u d xs

/-- Forgetting diagnostics and incomplete output yields ordinary composition
of partial functions. -/
theorem pipe_parse? (xs : List I) :
    (u.pipe d).parse? xs = (u.parse? xs).bind d.parse? :=
  Proofs.Formats.Parser.Event.pipe_parse? u d xs

end Silmaril.Formats.Parser.Event.Machine
