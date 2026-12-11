module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Defs
public import Silmaril.Logic.Lem.Recursion.Iteration.Partial
public import Silmaril.Logic.Lem.Recursion.Source.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Equations and domain of the two pinned source exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets
open Core
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
variable (isa : Bool) (δ : TyEnv 1) (dm : Bool) (f : Carrier isa δ → Carrier isa δ)

def qualified (k : Kind) : Classes.Qualified :=
  Library.Collections.project {erased := [Library.Collections.setType]}
    (Spine.Ordered.Qualified.scheme ⟨Library.Collections.setType, 0⟩ (k.type state))

def inventory {t ss} (p : Lem.Standard.Linked t ss) : Classes.Adapter.Inventory :=
  let m := p.prepared.classes.readNotes (w := p.development.world) p.development.files.extension.rules_eq
  Classes.Adapter.inventory m (Elaboration.publicNames p.development.exports)

theorem identity (k : Kind) :
    (value isa k).key = key k ∧
      (inventory (project isa)).context.qualified.lookup (key k) = some (qualified k) := by
  cases isa <;> cases k <;> constructor <;> lem_rfl

def expected : (k : Kind) → @Val _ (types isa) δ (.arr .bool (k.type state))
  | .bounded => fun d n g => (loop isa δ d g).bounded n
  | .unbounded => fun d g => (loop isa δ d g).complete (allNat isa) (fun _ => fallback isa δ)

theorem value_eq (k : Kind) : (value isa k).apply δ = expected isa δ k := by
  cases isa <;> cases k <;> lem_rfl

theorem bounded_value (n : Nat) :
    (value isa .bounded).apply δ dm n f = (loop isa δ dm f).bounded n :=
  congrFun (congrFun (congrFun (value_eq isa δ .bounded) dm) n) f

theorem unbounded_value :
    (value isa .unbounded).apply δ dm f = (loop isa δ dm f).complete (allNat isa) (fun _ => fallback isa δ) :=
  congrFun (congrFun (value_eq isa δ .unbounded) dm) f

theorem unbounded_solves : (loop isa δ dm f).Solves ((value isa .unbounded).apply δ dm f) := by
  rw [unbounded_value]
  exact Loop.uniform _ _ _

variable {isa δ dm f} {x y : Carrier isa δ}

theorem unbounded_trace (h : (loop isa δ dm f).Trace x y) : (value isa .unbounded).apply δ dm f x = y :=
  ((Loop.solves_iff ..).mp (unbounded_solves isa δ dm f)).1 x y h

theorem unbounded_outside (h : ¬(loop isa δ dm f).Domain x) :
    (value isa .unbounded).apply δ dm f x = fallback isa δ := by
  rw [unbounded_value]
  exact Loop.complete_outside _ _ _ h

/-- A bounded result justifies a return exactly when its test succeeds. -/
theorem trace_iff :
    (loop isa δ dm f).Trace x y ↔
      ∃ n : Nat, (value isa .bounded).apply δ dm n f x = y ∧ (loop isa δ dm f).stop y = true := by
  rw [Loop.trace_iff]
  simp only [bounded_value]
  rfl

/-- The native Isabelle replacement starts its while loop at the
seed with a strict comparison against that same seed. On the source
domain it agrees precisely when the initial source test succeeds. -/
theorem returns_seed_iff (h : (loop isa δ dm f).Domain x) :
    (value isa .unbounded).apply δ dm f x = x ↔ (loop isa δ dm f).stop x = true :=
  Loop.returns_seed_iff _ ((Loop.solves_iff ..).mp (unbounded_solves isa δ dm f)).1 h

end
end Silmaril.Logic.Lem.Recursion.Iteration.Sets
