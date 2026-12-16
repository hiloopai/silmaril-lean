module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Machine

/-!
# Exact steps of the relay in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for the source revision and attribution.
-/

public section
namespace SSA.LocalDivergence.Relay

open Nom
variable {w w' : World} {B : Finset ℤ}

@[simp] theorem pick_safe : engine.step ⟨.pick, ()⟩ w ≠ none := by
  simp [engine]

/-- Distinct capacities give distinct outcomes even after restricting the fresh name. -/
theorem pick_infinite (w : World) : (pickChoices w).Infinite :=
  Proofs.pick_infinite w

theorem pick_nonempty (w : World) : (pickChoices w).Nonempty :=
  (pick_infinite w).nonempty

@[simp] theorem read_safe_iff : engine.step ⟨.read, ()⟩ w ≠ none ↔ w ≠ none := by
  cases w <;> simp [engine]

@[simp] theorem write_safe_iff {m : Msg} :
    engine.step ⟨.write, m⟩ w ≠ none ↔ w ≠ none := by
  cases w <;> simp [engine]

theorem wait_blocked : engine.step ⟨.wait, ()⟩ w = some ∅ := rfl

@[simp] theorem wait_safe : engine.step ⟨.wait, ()⟩ w ≠ none := by
  simp [engine]

/-- Every capacity is available for every fresh name. Only that name is bound. -/
@[simp] theorem actStep_pick {b : ℤ × ℕ} :
    engine.ActStep ⟨.pick, ()⟩ w B b w' ↔ B = {b.1} ∧ b.1 ∉ supp w ∧ w' = w :=
  Proofs.actStep_pick

@[simp] theorem actStep_read {b : Msg} :
    engine.ActStep ⟨.read, ()⟩ w B b w' ↔ B = ∅ ∧ w = some (Excl.mk b) ∧ w' = w :=
  Proofs.actStep_read

@[simp] theorem actStep_write {m : Msg} :
    engine.ActStep ⟨.write, m⟩ w B () w' ↔ B = ∅ ∧ w ≠ none ∧ w' = some (Excl.mk m) :=
  Proofs.actStep_write

@[simp] theorem not_actStep_wait {b : PEmpty} :
    ¬ engine.ActStep ⟨.wait, ()⟩ w B b w' :=
  b.elim

/-- Renaming commutes with faults and transports the whole set of outcomes. -/
theorem equivariant : engine.Equivariant :=
  Proofs.equivariant

/-- No outcome exposes a name absent from the instruction and the input register. -/
theorem noInvent : engine.NoInvent :=
  Proofs.noInvent

/-- Steps preserve any compatible frame and transport across changes of frame. -/
theorem localAct (a : sig.Act) : engine.LocalAct a :=
  Proofs.localAct a

theorem persAct (a : sig.Act) : engine.PersAct a :=
  (localAct a).persAct

end SSA.LocalDivergence.Relay
