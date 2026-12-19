module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Cell
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Cell
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Coupling
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Projection

/-! Typed heap replies, currency of the transferred part, and scheduler projection. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime

open Silmaril.X86.MemoryModel.Tso
open _root_.SSA.SepAlg _root_.SSA.RAV
open LifetimeOwnership (Cell Event)
open SchedulerRA (value)
variable {s z : Data} {t j : Nat} {c : Cell} {b d : Byte} {g : History}

/-- Every positive stamp is possible at a fresh name. -/
theorem alloc_iff (h : Fresh s c.addr) :
    Reply s (.alloc t c b) z ↔ ∃ k : Time, z = s.stamp t c.addr b k :=
  Proofs.alloc_iff h

theorem fresh_of_alloc (h : Reply s (.alloc t c b) z) : Fresh s c.addr :=
  Proofs.fresh_of_alloc h

theorem after_alloc (h : Fresh s c.addr) (act : Reply s (.alloc t c b) z) :
    Holds s.mem z t c.addr b :=
  Proofs.after_alloc h act

/-- Extract a current separated part with the right erased payload. -/
theorem current {a : Nat} (h : Holds g s t a b) :
    ∃ p, Join p g s.mem ∧ Cur (s.view t) p ∧ (erase p).val a = some (value b) :=
  Proofs.current h

theorem view_spawn (s : Data) (t j : Nat) (nz : j ≠ 0) :
    (s.spawn t j).view j = s.view t :=
  Proofs.view_spawn s t j nz

theorem view_join (s : Data) (t j : Nat) (nz : j ≠ 0) (other : t ≠ j) :
    (s.join t j).view t = s.view t ⊔ s.view j :=
  Proofs.view_join s t j nz other

/-- The fresh worker inherits the publication. -/
theorem holds_spawn {a : Nat} (h : Holds g s t a b) (nz : j ≠ 0) :
    Holds g (s.spawn t j) j a b :=
  Proofs.holds_spawn h nz

/-- The joining thread absorbs the returning worker’s publication. -/
theorem holds_join {a : Nat} (h : Holds g s j a b) (nz : j ≠ 0) (other : t ≠ j) :
    Holds g (s.join t j) t a b :=
  Proofs.holds_join h nz other

/-- The timestamp must increase, and is otherwise unconstrained. -/
theorem write_iff (h : Holds g s t c.addr b) :
    Reply s (.write t c d) z ↔
      ∃ k : Time, (s.view t).ts c.addr < k.val ∧ z = s.stamp t c.addr d k :=
  Proofs.write_iff h

theorem after_write (h : Holds g s t c.addr b) (act : Reply s (.write t c d) z) :
    Holds g z t c.addr d :=
  Proofs.after_write h act

/-- After the child writes, a direct load at the waiting parent's view faults.
This probes memory without taking a scheduler step. -/
theorem stale_after_write (h : Holds g s t c.addr b) (nz : j ≠ 0) (other : t ≠ j)
    (act : Reply (s.spawn t j) (.write j c d) z) :
    (mach Nat).step ⟨.read, (c.addr, z.view t)⟩ z.mem = none :=
  Proofs.stale_after_write h nz other act

/-- A current reader sees the byte and preserves its view. -/
theorem read_iff (h : Holds g s t c.addr b) :
    Reply s (.read t c d) z ↔
      d = b ∧ z = ⟨s.views.setView (slot t) (s.view t), s.mem⟩ :=
  Proofs.read_iff h

/-- Deletion restores the exact passive frame. -/
theorem free_iff (h : Holds g s t c.addr b) :
    Reply s (.free t c) z ↔ z = ⟨s.views.setView (slot t) (s.view t), g⟩ :=
  Proofs.free_iff h

variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- Only finish acknowledgements stutter. -/
theorem project {σ τ : Pool X} {s z : Data} {es : List Event} (run : Runs σ s es τ z) :
    Execution Step ((σ, s.views), s.mem) (binders es) ((τ, z.views), z.mem) :=
  Proofs.project run

/-- Forget labels while retaining the concrete endpoint, including all views. -/
theorem reaches {p q : Config X} {bs : List (Finset Nat)} (run : Execution Step p bs q) :
    RPoolReaches (SSA.RAV.mach Nat) p.1 p.2 q.1 q.2 := by
  induction run with
  | nil => exact .refl _ _
  | cons step _ ih => exact .step step ih

/-- The actual RAV exit binds the union of the ordered step binders. -/
theorem exits {p q : Config X} {bs : List (Finset Nat)} {x : X}
    (run : Execution Step p bs q) (done : q.1.1.Done x) :
    RPoolExits (SSA.RAV.mach Nat) p.1 p.2 (bs.foldr (· ∪ ·) ∅) x q.2 :=
  Proofs.exits run done

/-- This is also the nominal result binder computed by `LifetimeOwnership.path_binders`. -/
theorem binder_union (es : List Event) :
    (binders es).foldr (· ∪ ·) ∅ = (es.filterMap Event.binder).toFinset :=
  Proofs.binder_union es

variable {q r : LifetimeOwnership.Cut X} {σ τ : Pool X} {es : List Event} {h k : Alloc.Heap}

/-- On an offered word, actual RAV replies suffice to construct the checked calls.
The idle bytes may be stale. No CSL or dispatcher safety premise is needed. -/
theorem couple {m : Silmaril.X86.MemoryModel.Tso.Mem}
    (eq : SchedulerRA.agrees (q.ledger.heap m).bytes (erase s.mem))
    (offers : Execution (LifetimeOwnership.Offer 0) q es r) (run : Runs σ s es τ z) :
    ∃ n, Coupled q (q.ledger.heap m) σ s es r (r.ledger.heap n) τ z :=
  Proofs.couple eq offers run

/-- Recover both executions and exact byte agreement at the final cut. -/
theorem Coupled.forget (go : Coupled q h σ s es r k τ z) :
    Execution (LifetimeOwnership.Offer 0) q es r ∧ Execution LifetimeOwnership.Calls h es k ∧
      Runs σ s es τ z ∧ SchedulerRA.agrees k.bytes (erase z.mem) :=
  Proofs.forget go

/-- The intermediate allocator and RAV configurations witness both halves of the same path. -/
theorem Coupled.split {xs ys : List Event} (go : Coupled q h σ s (xs ++ ys) r k τ z) :
    ∃ u l ρ d, Coupled q h σ s xs u l ρ d ∧ Coupled u l ρ d ys r k τ z :=
  Proofs.split_path go

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime
