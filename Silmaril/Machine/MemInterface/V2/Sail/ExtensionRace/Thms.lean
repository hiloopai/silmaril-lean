module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.FirstFault
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Transport

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace

open Control V2.X86 Silmaril.X86.MemoryModel.Tso CategoryTheory
open RaceUB (Action Policy clean)

variable {A : Interface.{0, 0}} {T F Q : Type} {sync : Edges T F} {p : Policy}
    {M N : Profile A T F} {P : Program (Extension.sum x86Interface A) T Q}
    {q q' : Q} {m u : Mem} {es : List (XEvent T ⊕ F)}

/-- With no private-step restriction this is the existing Sail scheduler. -/
theorem run_eq (all : ∀ t s, M.enabled t s) :
    run M P = P.run M.model.handle M.model.base.env :=
  Proofs.run_eq all

@[simp] theorem actions_left (sync : Edges T F) (xs : List (XEvent T)) :
    actions sync (xs.map Sum.inl) = xs.map Action.mem :=
  Proofs.actions_left sync xs

/-- Morphisms of extended models preserve mixed words if they also preserve readiness. -/
theorem of_hom (f : M.model ⟶ N.model)
    (gate : ∀ t s, M.enabled t s → N.enabled t (f.base.fn s))
    {s v} (h : Visible.Runs (run M P) (q, s) es (q', v)) :
    Visible.Runs (run N P) (q, f.base.fn s) es (q', f.base.fn v) :=
  Proofs.of_hom f gate h

variable [DecidableEq T]

/-- Every actual prefix is clean or already reaches a first fault. -/
theorem clean_or_fault {s} (h : Visible.Runs (run M P) (q, M.initial m) es (q', s)) :
    clean p [] (actions sync es) = true ∨ Fault M sync p P q m :=
  Proofs.clean_or_fault h

/-- Vertical inclusion for either race policy. -/
theorem base_to_checked (h : Runs M P q q' m es u) : Checked M sync p P q q' m es u :=
  Proofs.base_to_checked h

theorem checked_iff_of_no_fault (h : ¬ Fault M sync p P q m) :
    Checked M sync p P q q' m es u ↔ Runs M P q q' m es u :=
  ⟨fun run => (run.resolve_left h).2, base_to_checked⟩

/-- A stronger check may fault earlier than the first unordered pair of writes. -/
theorem fault_writesOnly_to_conflict (h : Fault M sync .writesOnly P q m) :
    Fault M sync .conflict P q m :=
  Proofs.fault_writesOnly_to_conflict h

theorem writesOnly_to_conflict (h : Checked M sync .writesOnly P q q' m es u) :
    Checked M sync .conflict P q q' m es u :=
  h.elim (fun bad => .inl (fault_writesOnly_to_conflict bad)) (fun run => base_to_checked run.2)

/-- A morphism must simulate both types of request and independent propagation. -/
theorem replay_of_hom (f : M.model ⟶ N.model) (start : f.base.fn (M.initial m) = N.initial m)
    (gate : ∀ t s, M.enabled t s → N.enabled t (f.base.fn s))
    (finish : ∀ s u, M.final s u → N.final (f.base.fn s) u) : Replay M N sync p P q m :=
  Proofs.replay_of_hom f start gate finish

theorem Replay.trans {K : Profile A T F} (f : Replay M N sync p P q m)
    (g : Replay N K sync p P q m) : Replay M K sync p P q m :=
  Proofs.replay_trans f g

theorem fault_mono (replay : Replay M N sync p P q m)
    (h : Fault M sync p P q m) : Fault N sync p P q m :=
  Proofs.fault_mono replay h

/-- Horizontal inclusion. The control endpoints, full word and byte heap are fixed. -/
theorem checked_mono (replay : Replay M N sync p P q m)
    (h : Checked M sync p P q q' m es u) : Checked N sync p P q q' m es u :=
  Proofs.checked_mono replay h

/-- For the diagonal into conflict-UB, only conflict-clean runs need replay. -/
theorem mixed_to_conflict (replay : Replay M N sync .conflict P q m)
    (h : Checked M sync .writesOnly P q q' m es u) :
    Checked N sync .conflict P q q' m es u :=
  checked_mono replay (writesOnly_to_conflict h)

/-- The same clean replay suffices for full conflict UB and for WW-only UB. -/
theorem checked_to_conflict (replay : Replay M N sync .conflict P q m)
    (h : Checked M sync p P q q' m es u) : Checked N sync .conflict P q q' m es u := by
  cases p with
  | conflict => exact checked_mono replay h
  | writesOnly => exact mixed_to_conflict replay h

/-- DRF collapse for either policy. Safety is required only on the target
of the conflict-clean replay. -/
theorem checked_iff_of_safe (forward : Replay N M sync p P q m)
    (back : Replay M N sync .conflict P q m) (safe : ¬ Fault N sync .conflict P q m) :
    Checked M sync p P q q' m es u ↔ Runs N P q q' m es u :=
  ⟨fun h => (checked_iff_of_no_fault safe).mp (checked_to_conflict back h),
    fun h => checked_mono forward (base_to_checked h)⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace
