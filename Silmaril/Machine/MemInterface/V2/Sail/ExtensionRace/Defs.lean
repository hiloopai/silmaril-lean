module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Defs

/-!
# Race policies on typed Sail extensions

The scheduler keeps the full event word. Only the input to the happens-before
monitor may omit an API event. See the [contract](README.md).
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace

open Control V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (Action Policy Sync)

variable {A : Interface.{0, 0}} {T F Q : Type}

/-- A successful API event may transmit one happens-before edge. -/
abbrev Edges (T F : Type) := F → Option (T × Sync T)

/-- Plain requests retain their returned bytes. Omission affects only the monitor. -/
def actions (sync : Edges T F) (es : List (XEvent T ⊕ F)) : List (Action T) :=
  es.filterMap (Sum.elim (fun e => some (.mem e))
    (fun f => (sync f).map (fun (t, op) => .sync t op)))

/-- State, typed requests and propagation are those of the actual extension.
The gate covers private steps and plain offers. The extra handler decides
which API calls may succeed, including resumption of a blocked thread. -/
structure Profile (A : Interface.{0, 0}) (T F : Type) : Type 1 where
  model : Extension.Extended x86Interface A T (XEvent T) F
  initial : Mem → model.base.State
  final : model.base.State → Mem → Prop
  enabled : T → model.base.State → Prop
  plain : ∀ {t c r e s v}, model.base.handle t c r e s v → Observes t c r e ∧ enabled t s

variable (M : Profile A T F) (P : Program (Extension.sum x86Interface A) T Q)

/-- Keep all real handler and environment ticks. Gate private steps as well. -/
def run : Cslib.LTS (Q × M.model.base.State) (Tick T (XEvent T ⊕ F)) where
  Tr x z y := (P.run M.model.handle M.model.base.env).Tr x z y ∧
    match z with
    | .silent t => M.enabled t x.2
    | _ => True

/-- Only completed observations are subject to the final-memory test. -/
def Runs (q q' : Q) (m : Mem) (es : List (XEvent T ⊕ F)) (u : Mem) : Prop :=
  ∃ v, Visible.Runs (run M P) (q, M.initial m) es (q', v) ∧ M.final v u

variable [DecidableEq T]

/-- Fault at issue. All preceding replies, including API replies, have been
validated. The racing reply witnesses an offer and need not be feasible. -/
def Fault (M : Profile A T F) (sync : Edges T F) (p : Policy)
    (P : Program (Extension.sum x86Interface A) T Q) (q : Q) (m : Mem) : Prop :=
  ∃ pre a s t c r e b, Visible.Runs (run M P) (q, M.initial m) pre (a, s) ∧
    M.enabled t s ∧ P.issue a t (.inl c) r b ∧ Observes t c r e ∧
    RaceUB.clean p [] (actions sync pre) = true ∧
    RaceUB.detects p ((actions sync pre).foldl RaceUB.record []) (.mem e) = true

/-- A reachable fault admits every observation from this start. -/
def Checked (M : Profile A T F) (sync : Edges T F) (p : Policy)
    (P : Program (Extension.sum x86Interface A) T Q) (q q' : Q)
    (m : Mem) (es : List (XEvent T ⊕ F)) (u : Mem) : Prop :=
  Fault M sync p P q m ∨ (RaceUB.clean p [] (actions sync es) = true ∧ Runs M P q q' m es u)

/-- Sufficient even when replay needs the whole finite prefix (for instance
to assign timestamps). Preserve readiness at every clean prefix, including
undrained ones. Preserve the observed heap whenever the final test holds. -/
def Replay (M N : Profile A T F) (sync : Edges T F) (p : Policy)
    (P : Program (Extension.sum x86Interface A) T Q) (q : Q) (m : Mem) : Prop :=
  ∀ ⦃es a s⦄, Visible.Runs (run M P) (q, M.initial m) es (a, s) →
    RaceUB.clean p [] (actions sync es) = true →
    ∃ v, Visible.Runs (run N P) (q, N.initial m) es (a, v) ∧
      (∀ t, M.enabled t s → N.enabled t v) ∧ (∀ u, M.final s u → N.final v u)

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace
