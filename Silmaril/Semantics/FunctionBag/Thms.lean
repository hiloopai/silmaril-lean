module

public import Silmaril.Semantics.FunctionBag.Defs
import Silmaril.Proofs.Semantics.FunctionBag.Basic

@[expose] public section

namespace Silmaril.Semantics.FunctionBag

variable {ABI Effect Place : Type} {s t : Shape ABI Effect} {policy : LinkPolicy ABI Effect Place}

theorem LinkWitness.flatten_valid [DecidableEq ABI] [DecidableEq Effect] (w : LinkWitness s policy)
    (valid : s.Valid) : w.flatten.Valid := Proofs.flatten_valid w valid

theorem LinkWitness.remaining_iff (w : LinkWitness s policy) (i : Import ABI Effect) :
    i ∈ w.remaining ↔ i ∈ s.imports ∧ w.resolve i.cut.name = none := Proofs.remaining_iff w i

theorem LinkWitness.ambient_export [DecidableEq ABI] [DecidableEq Effect] (w : LinkWitness s policy)
    {o : Export ABI Effect} (listed : o ∈ s.exports) (ambient : o.cut.fromSite = none) :
    o ∈ w.flatten.exports := by
  simp [LinkWitness.flatten, ambient, listed]

/-- Flattening preserves dispatch admissibility at the same caller. For a
resolved import the target is now internal, and effects retain the same bound. -/
theorem LinkWitness.dispatch_allowed [DecidableEq ABI] [DecidableEq Effect]
    (w : LinkWitness s policy) (valid : s.Valid) {caller : FunctionId} {move : Transfer}
    (allowed : s.Allows caller move) : w.flatten.Allows caller (w.dispatch move) :=
  Proofs.dispatch_allowed w valid allowed

theorem LinkWitness.resolved_effect
    (w : LinkWitness s policy) {b : Binding ABI Effect} (listed : b ∈ w.bindings)
    {e : Effect} (observed : e ∈ b.offered.effects) : e ∈ b.required.effects :=
  (w.checked.2 b listed).2.2.2.2.2.1 e observed

/-- A trace already justified by the provider's advertised contract fits
both the resolved import's allowance and the flat bag's effect bound. -/
theorem LinkWitness.provider_effects [DecidableEq ABI] [DecidableEq Effect]
    (w : LinkWitness s policy) (valid : s.Valid) {b : Binding ABI Effect}
    (listed : b ∈ w.bindings) {trace : List Effect}
    (guarantee : ∀ e ∈ trace, e ∈ b.offered.effects) :
    ∀ e ∈ trace, e ∈ b.required.effects ∧ e ∈ w.flatten.effects := by
  have imported := (w.checked.2 b listed).1
  intro e seen
  have allowed := w.resolved_effect listed (guarantee e seen)
  exact ⟨allowed, (valid.2.2.2.2.1 _ imported).2 e allowed⟩

theorem LinkWitness.wired_allowed [DecidableEq ABI] [DecidableEq Effect] {State : Type}
    (w : LinkWitness s policy) (valid : s.Valid) {step : Step State Effect}
    {f before trace move after} (wired : w.wiredStep (Step.Within s step) f before trace move after) :
    Step.Within w.flatten (w.wiredStep step) f before trace move after := by
  obtain ⟨original, ⟨step, allowed⟩, rfl⟩ := wired
  exact ⟨⟨original, step, rfl⟩, w.dispatch_allowed valid allowed⟩

theorem Matching.allows (m : Matching s t) {f : FunctionId} {move : Transfer}
    (allowed : s.Allows f move) : t.Allows (m.rename.function f) (m.rename.transfer move) :=
  Proofs.allows_rename m allowed

/-- Every admitted finite source run has a paired target run with the same
effect trace and a related state at the matching boundary. -/
theorem Validation.lift {Src Dst : Type} (m : Matching s t) {source : Step Src Effect}
    {target : Step Dst Effect} {reachable : FunctionId → Src → Prop} {related : Src → Dst → Prop}
    (valid : Validation m source target reachable related) {f before trace port after}
    (run : Run source f before trace port after) (initial : reachable f before)
    {other : Dst} (relatedEntry : related before other) :
    ∃ finish, Run (Step.Within t target) (m.rename.function f) other trace
        (port.map m.rename.importName) finish ∧
      related after finish ∧ m.Boundary port ∧ ∀ e ∈ trace, e ∈ s.effects ∧ e ∈ t.effects :=
  Proofs.lift m valid run initial relatedEntry

/-- At fixed indices, a union of sound proposals stays below the same semantic
ceiling. The same law applies to the other powersets of witnesses. -/
theorem Bag.Rel.sSup_sound {B R C Q : Type} {ceiling : Bag.Rel s t B R C Q}
    {proposals : Set (Bag.Rel s t B R C Q)} (sound : ∀ p ∈ proposals, p ≤ ceiling) :
    sSup proposals ≤ ceiling := sSup_le sound

end Silmaril.Semantics.FunctionBag
