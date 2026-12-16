module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.Inclusion
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.Gate

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder

open Control V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (Action Policy)

variable {T Q : Type} [DecidableEq T] {P : Program x86Interface T Q}
    {q q' : Q} {m u : Mem} {es : List (XEvent T)} {b : Model} {p : Policy}

/-- Exact agreement with the existing SC interpretation of both policies. -/
theorem checked_sc_iff :
    Checked .sc p P q q' m es u ↔ RaceUB.Runs p P q q' m es u :=
  Proofs.checked_sc_iff

/-- TSO endpoints drain on the defined branch only. -/
theorem checked_tso_iff :
    Checked .tso p P q q' m es u ↔ Fault .tso p P q m ∨
      (RaceUB.clean p [] (es.map Action.mem) = true ∧ Visible.Runs P.schedule q es q' ∧
        Execution XWeakStep (xembed m) es (xembed u)) := by
  rw [Checked, Runs, Visible.tso_execution_iff _ _ _ (xembed m) _ _ (.inr fun _ => rfl)]

/-- RA observations are the first-fault interpretation of the independent view machine. -/
theorem checked_ra_iff :
    Checked .ra p P q q' m es u ↔
      RaceUB.Accepts P.schedule Action.mem p RA.Step RA.finalMem q q' (RA.initial m) es u :=
  Proofs.checked_ra_iff

/-- The bottom row preserves endpoints and the entire word. -/
theorem sc_to_tso (h : Runs .sc P q q' m es u) : Runs .tso P q q' m es u :=
  Visible.of_sc h

theorem tso_to_ra (h : Runs .tso P q q' m es u) : Runs .ra P q q' m es u :=
  RA.of_tso h (fun _ => rfl)

theorem sc_to_base (h : Runs .sc P q q' m es u) : Runs b P q q' m es u :=
  Proofs.sc_to_base h

theorem base_to_ra (h : Runs b P q q' m es u) : Runs .ra P q q' m es u :=
  Proofs.base_to_ra h

/-- Vertical arrows, including all three write/write UB interpretations. -/
theorem base_to_checked (h : Runs b P q q' m es u) : Checked b p P q q' m es u :=
  Proofs.base_to_checked h

theorem checked_iff_of_no_fault (safe : ¬ Fault b p P q m) :
    Checked b p P q q' m es u ↔ Runs b P q q' m es u :=
  ⟨fun h => (h.resolve_left safe).2, base_to_checked⟩

/-- The same racing request is reachable under TSO. -/
theorem fault_sc_to_tso (h : Fault .sc p P q m) : Fault .tso p P q m :=
  Proofs.fault_sc_to_tso h

/-- Even a prefix with undrained buffers has an RA replay up to the offer. -/
theorem fault_tso_to_ra (h : Fault .tso p P q m) : Fault .ra p P q m :=
  Proofs.fault_tso_to_ra h

/-- Horizontal arrows for a fixed policy. Take `.writesOnly` for the upper row. -/
theorem checked_sc_to_tso (h : Checked .sc p P q q' m es u) : Checked .tso p P q q' m es u :=
  h.imp fault_sc_to_tso (fun ⟨ok, run⟩ => ⟨ok, sc_to_tso run⟩)

theorem checked_tso_to_ra (h : Checked .tso p P q q' m es u) : Checked .ra p P q q' m es u :=
  h.imp fault_tso_to_ra (fun ⟨ok, run⟩ => ⟨ok, tso_to_ra run⟩)

/-- Transfer a reachable fault to the full detector on a second machine
by replaying conflict-free prefixes. Works with synchronization actions. -/
theorem fault_replay {E S V : Type} {L : Cslib.LTS Q (Tick T E)} {act : E → Action T}
    {src : S → E → S → Prop} {dst : V → E → V → Prop} {s : S} {v : V}
    (replay : ∀ xs a, Execution src s xs a → RaceUB.clean .conflict [] (xs.map act) = true →
      ∃ y, Execution dst v xs y)
    (h : RaceUB.Fault L act p src q s) :
    RaceUB.Fault L act .conflict dst q v :=
  Proofs.fault_replay replay h

/-- If even RA can reach a WW race, SC can reach a full conflict,
possibly earlier and of a different kind. -/
theorem fault_to_conflict (h : Fault b p P q m) : Fault .sc .conflict P q m :=
  Proofs.fault_to_conflict h

theorem fault_conflict_iff : Fault b .conflict P q m ↔ Fault .sc .conflict P q m :=
  Proofs.fault_conflict_iff

/-- In contrast to full conflicts, WW fault reachability depends on the
memory model governing earlier replies. A stale read enables a second store. -/
theorem ww_fault_gap : ∃ P : Program x86Interface Bool Nat,
    Fault .tso .writesOnly P 0 Litmus.zeroMem ∧ ¬ Fault .sc .writesOnly P 0 Litmus.zeroMem :=
  Proofs.ww_fault_gap

/-- The final arrow applies in particular to RA with WW-only UB. -/
theorem checked_to_conflict (h : Checked b p P q q' m es u) :
    RaceUB.Runs .conflict P q q' m es u :=
  Proofs.checked_to_conflict h

/-- Choosing SC, TSO or RA underneath full conflict UB gives the same semantics. -/
theorem checked_conflict_iff :
    Checked b .conflict P q q' m es u ↔ RaceUB.Runs .conflict P q q' m es u :=
  Proofs.checked_conflict_iff

/-- Absence of an SC-reachable full conflict collapses the entire diagram. -/
theorem checked_iff_sc_of_no_conflict (safe : ¬ Fault .sc .conflict P q m) :
    Checked b p P q q' m es u ↔ Runs .sc P q q' m es u :=
  ⟨fun h => (RaceUB.runs_iff_of_no_fault safe).mp (checked_to_conflict h),
    fun h => base_to_checked (sc_to_base h)⟩

theorem base_iff_sc_of_no_conflict (safe : ¬ Fault .sc .conflict P q m) :
    Runs b P q q' m es u ↔ Runs .sc P q q' m es u :=
  ⟨fun h => (RaceUB.ra_iff_sc_of_no_fault safe).mp (base_to_ra h), sc_to_base⟩

open RaceUB.Protocol in
/-- The final inclusion also holds when the protocol checks mutexes and
thread lifetimes and transmits release views on successful synchronization. -/
theorem protocol_checked_ra_to_conflict {P : Program (extended T) T Q}
    {q q' : Q × World T} {as : List (Action T)}
    (h : RaceUB.Accepts (schedule P) id p RAStep (fun s => RA.finalMem s.bytes)
      q q' (RAState.embed (RA.initial m)) as u) :
    RaceUB.Protocol.Runs .conflict P q q' m as u :=
  Proofs.protocol_checked_ra_to_conflict h

omit [DecidableEq T] in
/-- The endpoint may be filtered and the word and heap hidden after comparison. -/
theorem outcomes_mono {O : Type _} {done : Q → Prop}
    {project : Q → List (XEvent T) → Mem → O}
    {R S : Q → Mem → List (XEvent T) → Mem → Prop}
    (incl : ∀ {a xs v}, R a m xs v → S a m xs v) :
    outcomes m done project R ⊆ outcomes m done project S := by
  rintro _ ⟨a, xs, v, h, hd, ho⟩
  exact ⟨a, xs, v, incl h, hd, ho⟩

/-- Both rows, the vertical arrows and the final arrow in the behaviour-set
order, for any common observation of defined or undefined endpoints. -/
theorem ladder {O : Type _} (P : Program x86Interface T Q) (q : Q) (m : Mem)
    (done : Q → Prop) (project : Q → List (XEvent T) → Mem → O) :
    let base := fun b => outcomes m done project (Runs b P q)
    let ww := fun b => outcomes m done project (Checked b .writesOnly P q)
    let full := outcomes m done project (RaceUB.Runs .conflict P q)
    base .sc ⊆ base .tso ∧ base .tso ⊆ base .ra ∧ (∀ b, base b ⊆ ww b) ∧
    ww .sc ⊆ ww .tso ∧ ww .tso ⊆ ww .ra ∧ ww .ra ⊆ full :=
  ⟨outcomes_mono sc_to_tso, outcomes_mono tso_to_ra, fun _ => outcomes_mono base_to_checked,
    outcomes_mono checked_sc_to_tso, outcomes_mono checked_tso_to_ra,
    outcomes_mono checked_to_conflict⟩

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder
