module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceUB.Footprint.Soundness

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint

open Silmaril.X86.MemoryModel.Tso V2.X86
open While (Thread)

variable {A : XEvent Thread → Prop}

/-- Every offer in an arbitrary finite control prefix satisfies the bound. -/
theorem visible {p q : Code} {es : List (XEvent Thread)} (h : Within A [] p)
    (run : Visible.Runs (While.program x86Interface).schedule p es q) :
    ∀ e ∈ es, A e :=
  Proofs.visible h run

/-- If all potentially conflicting pairs have one owner, no baseline
can reach a racing offer. This sufficient criterion does not require completion. -/
theorem no_fault {p : Code} {policy : Policy} {S : Type}
    (step : S → XEvent Thread → S → Prop) (s : S) (h : Within A [] p)
    (owners : ∀ e f, A e → A f → conflicts policy e f = true → e.thread = f.thread) :
    ¬ Fault (While.program x86Interface).schedule Action.mem policy step p s :=
  Proofs.no_fault step s h owners

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint
