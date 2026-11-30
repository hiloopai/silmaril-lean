module

public import Silmaril.Semantics.Categories.Duoidal.Examples.Brookes.Carrier.Defs
import Silmaril.Proofs.Semantics.Categories.Duoidal.Examples.Brookes.Carrier

public section

namespace Silmaril.Semantics.Categories.Duoidal.Examples.Brookes

open Silmaril.Semantics.Brookes

universe u

variable {Store : Type u}

theorem seq_mono {a a' b b' : Command Store} (ha : a ≤ a') (hb : b ≤ b') :
    Command.seq a b ≤ Command.seq a' b' :=
  Proofs.Semantics.Categories.Duoidal.Examples.Brookes.seq_mono ha hb

theorem parallel_mono {a a' b b' : Command Store} (ha : a ≤ a') (hb : b ≤ b') :
    Command.parallel a b ≤ Command.parallel a' b' :=
  Proofs.Semantics.Categories.Duoidal.Examples.Brookes.parallel_mono ha hb

theorem parallel_assoc (a b c : Command Store) :
    Command.parallel (Command.parallel a b) c = Command.parallel a (Command.parallel b c) :=
  Proofs.Semantics.Categories.Duoidal.Examples.Brookes.parallel_assoc a b c

/-- A shuffle respecting the barrier between stages is also a lane-wise interleaving. -/
theorem exchange (a b c d : Command Store) :
    Command.seq (Command.parallel a b) (Command.parallel c d) ≤
      Command.parallel (Command.seq a c) (Command.seq b d) :=
  Proofs.Semantics.Categories.Duoidal.Examples.Brookes.exchange a b c d

/-- A store gap between stages allows this word in the staged language. -/
theorem staged_word : staged.accepts [(1, 2), (0, 1)] () :=
  Proofs.Semantics.Categories.Duoidal.Examples.Brookes.staged_word

/-- The independent lanes can complete `0 → 2` by running the right transition first. -/
theorem reverse_schedule : independent.completes 0 2 () ∧ ¬ staged.completes 0 2 () :=
  Proofs.Semantics.Categories.Duoidal.Examples.Brookes.reverse_schedule

/-- The two-transition word itself also distinguishes the independent and staged products. -/
theorem reverse_word :
    independent.accepts [(0, 1), (1, 2)] () ∧ ¬ staged.accepts [(0, 1), (1, 2)] () :=
  Proofs.Semantics.Categories.Duoidal.Examples.Brookes.reverse_word

theorem no_reverse_inclusion : ¬ independent ≤ staged :=
  fun h => reverse_schedule.2 (h (trace := [(0, 2)]) (result := ()) reverse_schedule.1)

end Silmaril.Semantics.Categories.Duoidal.Examples.Brookes
