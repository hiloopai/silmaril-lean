module

public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Models
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.SQLiteMutex.Invariant
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.SQLiteMutex.Projection

/-! # Restriction, linearization and exclusion for defined SQLite runs -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex

open Silmaril.X86.MemoryModel.Tso V2.X86 CategoryTheory

variable {I : Interface.{0, 0}} {T S E V Q : Type} {s : State T} {t : T}

theorem map_slot {A : Type} (f : Slot T → A) (k : Nat) (v : Slot T) :
    (fun i => f ((s.put k v).slot i)) = Function.update (fun i => f (s.slot i)) k (f v) :=
  Proofs.map_slot f k v

theorem static_lookup (id : Int) (lo : 2 ≤ id) (hi : id ≤ 13) :
    allocate s t true id = .done (some (id.toNat - 2)) .keep := by
  simp [allocate, lo, show ¬ (id < 0 ∨ id > 13) by omega]

theorem initial_valid : (initial : State T).Valid := Proofs.initial_valid

theorem fresh (h : s.Valid) : s.slot s.next = .unused := Proofs.fresh h

theorem valid_edit (d : Edit s t) (h : s.Valid) : d.apply.Valid := Proofs.valid_edit d h

theorem next_mono (d : Edit s t) : s.next ≤ d.apply.next := by
  cases d <;> simp [Edit.apply, State.put]

/-- Even across free, a key cannot return to the fresh pool. -/
theorem persists (d : Edit s t) (k : Nat) (h : s.slot k ≠ .unused) :
    d.apply.slot k ≠ .unused := by
  cases d <;> simp [Edit.apply, State.put, Function.update_apply, h] <;> split <;> simp_all

/-- The two race monitors receive identical synchronization and byte events. -/
theorem actions (es : List (XEvent T ⊕ Event T)) :
    ExtensionRace.actions Event.sync es =
      (es.filterMap observe).map (Sum.elim RaceUB.Action.mem Mutex.action) :=
  Proofs.actions es

theorem initial_owners : (initial : State T).owners = fun _ => none := by
  funext k
  by_cases h : k < 12 <;> simp [initial, State.owners, h, Slot.owner]

variable [DecidableEq T]

/-- All feasible prefixes preserve the static, freshness and depth invariants. -/
theorem valid_run {M : Extension.Model I T E} {vis : Mutex.Visibility T M.State V} {mode : Mode}
    {P : Control.Program (Extension.sum I api) T Q}
    {a b : Q × Joint M.State T V} {es : List (E ⊕ Event T)}
    (run : Visible.Runs (P.run (extend mode M vis).handle (extend mode M vis).base.env) a es b)
    (start : a.2.2.1.Valid) : b.2.2.1.Valid :=
  Proofs.valid_run run start

theorem transfer (d : Edit s t) :
    match d.edge with
    | none => d.apply.owners = s.owners
    | some op => Mutex.Transfer s.owners (t, op) d.apply.owners :=
  Proofs.transfer d

/-- Mutex calls never write ordinary bytes. In RA the issuer view may change. -/
theorem sc_frame {mode c r e} {a b : Joint Mem T Unit}
    (h : (sc mode).extra t c r e a b) : b.1 = a.1 := by
  obtain ⟨_, d, _, _, _, hv⟩ := h
  cases he : d.edge <;> simp only [publish, he] at hv
  · exact hv.1
  · exact hv

theorem tso_frame {mode c r e} {a b : Joint (XState T) T Unit}
    (h : (tso mode).extra t c r e a b) : b.1 = a.1 := by
  obtain ⟨_, d, _, _, _, hv⟩ := h
  cases he : d.edge <;> simp only [publish, he] at hv
  · exact hv.1
  · exact hv.2

theorem ra_frame {mode c r e} {a b : Joint (RA.State T) T Mutex.Views}
    (h : (ra mode).extra t c r e a b) : RA.finalMem b.1 = RA.finalMem a.1 := by
  obtain ⟨_, d, _, _, _, hv⟩ := h
  cases he : d.edge <;> simp only [publish, he] at hv
  · rw [hv.1]
  · rename_i op; rw [hv.1]; cases op <;> rfl

theorem forget_extend (mode : Mode) (M : Extension.Model I T E)
    (vis : Mutex.Visibility T M.State V) :
    (forget I T E).obj (extend mode M vis) = Extension.frame M (State T × V) := rfl

/-- Exact satisfaction of finite memory-only observations, at any fixed
resource state. Mixed runs need the separate projection below. -/
theorem memory_only (mode : Mode) (M : Extension.Model I T E)
    (vis : Mutex.Visibility T M.State V) (l : State T × V) (P : Control.Program I T Q)
    (a b : Q × M.State) (es : List E) :
    Visible.Runs ((P.map (Extension.inl I api)).run
      (extend mode M vis).handle (extend mode M vis).base.env)
        (a.1, a.2, l) (es.map Sum.inl) (b.1, b.2, l) ↔ Visible.Runs (P.run M.handle M.env) a es b :=
  (Extension.memory_visible (extend mode M vis) P _ es _).trans
    (Extension.frame_visible M l P a es b)

variable {mode : Mode} {vis : Mutex.Visibility T S V}
  {H : Control.Handler x86Interface T (XEvent T) S} {env : S → S → Prop}
  {P : Control.Program interface T Q} {a b : Q × Joint S T V} {es : List (XEvent T ⊕ Event T)}

/-- Forward simulation with the same control endpoints, memory and
publication. Inner recursive operations become private control ticks. -/
theorem projection
    (run : Visible.Runs (P.run (extend mode ⟨S, H, env⟩ vis).handle
      (extend mode ⟨S, H, env⟩ vis).base.env) a es b) :
    Visible.Runs ((abstractProgram mode P).run (Mutex.extend H env vis).handle
      (Mutex.extend H env vis).base.env) (a.1, project a.2) (es.filterMap observe)
        (b.1, project b.2) :=
  Proofs.projection run

/-- Recursion does not let a second thread acquire before the final leave. -/
theorem exclusion {k : Nat}
    (run : Visible.Runs (P.run (extend mode ⟨S, H, env⟩ vis).handle
      (extend mode ⟨S, H, env⟩ vis).base.env) a es b)
    (held : a.2.2.1.owners k = some t)
    (noRelease : .inr (t, .unlock k) ∉ es.filterMap observe) :
    b.2.2.1.owners k = some t ∧ ∀ u, .inr (u, .lock k) ∉ es.filterMap observe :=
  Mutex.exclusion (Mutex.ownership (projection run)) held noRelease

/-- At issue, every overlapping byte needs protection in the preceding
projected word and ownership by the issuer now. No drainage assumption. -/
theorem protected_no_race (policy : RaceUB.Policy) (f : XEvent T)
    (run : Visible.Runs (P.run (extend mode ⟨S, H, env⟩ vis).handle
      (extend mode ⟨S, H, env⟩ vis).base.env) a es b)
    (guard : ∀ x, RaceUB.Covers f x → ∃ k,
      Mutex.Protected k x (a.2.2.1.owners k) (es.filterMap observe) ∧
        b.2.2.1.owners k = some f.thread) :
    RaceUB.detects policy ((ExtensionRace.actions Event.sync es).foldl RaceUB.record [])
      (.mem f) = false := by
  rw [actions]
  exact Mutex.protected_no_race policy f (Mutex.ownership (projection run)) guard

/-- Even under RA, each protected load sees the last issued store to the byte. -/
theorem ra_publication {m : Mem} {q q' : Q} {k x : Nat} {z : Joint (RA.State T) T Mutex.Views}
    (run : Visible.Runs (P.run (ra mode).handle (ra mode).base.env)
      (q, RA.initial m, initial, fun _ _ => 0) es (q', z))
    (guard : Mutex.Protected k x none (es.filterMap observe)) :
    Execution (Mutex.ByteStep x) (m x) (es.filterMap observe) (RA.finalMem z.1 x) := by
  have h := projection run
  simp only [project, initial_owners] at h
  exact Mutex.ra_publication h guard

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex
