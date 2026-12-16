module

public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Models
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Thms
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

theorem next_mono (d : Edit s t) : s.next ≤ d.apply.next := by
  cases d <;> simp [Edit.apply, State.put]

/-- Even across free, a key cannot return to the fresh pool. -/
theorem persists (d : Edit s t) (k : Nat) (h : s.slot k ≠ .unused) :
    d.apply.slot k ≠ .unused := by
  cases d <;> simp [Edit.apply, State.put, Function.update_apply, h] <;> split <;> simp_all

variable [DecidableEq T]

theorem transfer (d : Edit s t) :
    match d.edge with
    | none => d.apply.owners = s.owners
    | some op => Mutex.Transfer s.owners (t, op) d.apply.owners :=
  Proofs.transfer d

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

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex
