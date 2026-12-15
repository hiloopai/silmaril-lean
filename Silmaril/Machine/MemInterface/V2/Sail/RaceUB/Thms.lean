module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceUB.Detector
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceUB.FirstFault

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB

open Silmaril.X86.MemoryModel.Tso
open Control V2.X86
open Cslib (LTS)

variable {T Q E S V : Type}

/-- Overlap is exact down to a single shared byte, including empty spans. -/
theorem conflicts_iff (p : Policy) (e f : XEvent T) :
    conflicts p e f = true ↔
      p.matches e f = true ∧ ∃ x, Covers e x ∧ Covers f x :=
  Proofs.conflicts_iff p e f

/-- Thread order survives arbitrary intervening synchronization. -/
theorem hb_same_thread {e f : XEvent T} (as : List (Action T)) (h : e.thread = f.thread) :
    HB e as f :=
  Proofs.hb_same_thread as h

/-- Compose paths through a middle access occurrence. -/
theorem hb_trans {e f g : XEvent T} {xs ys : List (Action T)}
    (h : HB e xs f) (k : HB f ys g) : HB e (xs ++ .mem f :: ys) g :=
  Silmaril.Memory.Execution.append h (.cons (.inl rfl) k)

/-- Without explicit synchronization, HB between distinct access occurrences
is precisely thread order, even across MFENCE. -/
theorem hb_mem (e f : XEvent T) (es : List (XEvent T)) :
    HB e (es.map Action.mem) f ↔ e.thread = f.thread :=
  Proofs.hb_mem e f es

/-- Every visible prefix ends at a reachable state of the same transition system. -/
theorem visible_prefix {L : LTS Q (Tick T E)} {q q' : Q} {xs ys : List E}
    (h : Visible.Runs L q (xs ++ ys) q') : ∃ a, Visible.Runs L q xs a :=
  Proofs.visible_prefix h

variable [DecidableEq T]

/-- The online detector is exact for the temporal path definition of HB. -/
theorem detects_iff (p : Policy) (as : List (Action T)) (f : XEvent T) :
    detects p (as.foldl record []) (.mem f) = true ↔
      ∃ pre e between, as = pre ++ .mem e :: between ∧
        conflicts p e f = true ∧ ¬ HB e between f :=
  Proofs.detects_iff p as f

variable {act : E → Action T} {p : Policy}
    {L : LTS Q (Tick T E)} {step : S → E → S → Prop} {base : V → E → V → Prop}
    {q q' : Q} {s s' : S} {v : V} {es : List E}

/-- To reach the first race it suffices to replay clean prefixes. Nothing
about later control or the first racing reply needs to be simulated. -/
theorem clean_or_fault (ctrl : Visible.Runs L q es q') (run : Execution step s es s')
    (replay : ∀ pre a, Execution step s pre a → clean p [] (pre.map act) = true →
      ∃ b, Execution base v pre b) :
    clean p [] (es.map act) = true ∨ Fault L act p base q v :=
  Proofs.clean_or_fault ctrl run replay

/-- Any execution of the baseline survives its own first-fault interpretation. -/
theorem accepts_of_execution (memory : S → Mem)
    (ctrl : Visible.Runs L q es q') (run : Execution step s es s') :
    Accepts L act p step memory q q' s es (memory s') :=
  Proofs.accepts_of_execution memory ctrl run

/-- A fault is exactly a clean, typed handler execution followed by a racing offer. -/
theorem sc_fault_iff {P : Program x86Interface T Q} {m : Mem} :
    Fault P.schedule Action.mem p SCStep q m ↔
      ∃ pre a v t c r e b, Visible.Runs (P.run sc noEnv) (q, m) pre (a, v) ∧
        P.issue a t c r b ∧ Observes t c r e ∧ clean p [] (pre.map Action.mem) = true ∧
        detects p ((pre.map Action.mem).foldl record []) (.mem e) = true :=
  Proofs.sc_fault_iff

/-- On programs with no reachable fault, exactly the existing typed SC runs remain. -/
theorem runs_iff_of_no_fault {P : Program x86Interface T Q} {m u : Mem} {es : List (XEvent T)}
    (h : ¬ Fault P.schedule Action.mem p SCStep q m) :
    Runs p P q q' m es u ↔ Visible.Runs (P.run sc noEnv) (q, m) es (q', u) :=
  Proofs.runs_iff_of_no_fault h

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB
