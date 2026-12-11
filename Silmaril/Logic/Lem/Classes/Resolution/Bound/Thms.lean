module

public import Silmaril.Logic.Lem.Classes.Resolution.Bound.Defs
public import Silmaril.Logic.Lem.Classes.Grouping.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Resolution.Bound

/-! # Completeness of ranked instance search, including source tuple arities -/

public section
namespace Silmaril.Logic.Lem.Classes
open Core

variable {F : Fragment} {N n k : Nat} {rank : Class → Fin N}
  {rs : List (Entry F)} {g : Goal n} {p : Evidence F g}

/-- Interleaving entries of different classes does not change priority.
Equality here includes the full factory tree, misses and exhaustion. -/
theorem resolve_of_class_order {ss : List (Entry F)}
    (h : ∀ c, Search.candidates rs c = Search.candidates ss c) (g : Goal n) (k : Nat) :
    resolve rs k g = resolve ss k g :=
  Proofs.Bound.class_order h g k

namespace RankedDefaults

/-- Every matching candidate, even one eventually skipped, reduces the bound. -/
theorem premise_lt (h : RankedDefaults rs rank) {r : Entry F} (hr : r ∈ rs)
    (σ : r.Args n) (hn : isParam (r.result σ).arg = false) (i : r.Index) :
    Search.bound rank (r.premise σ i) < Search.bound rank (r.result σ) :=
  Proofs.Bound.premise_bound h hr σ hn i

theorem decides (h : RankedDefaults rs rank) (hk : Search.bound rank g ≤ k) :
    resolve rs k g ≠ .exhausted :=
  Proofs.Bound.decides h hk

theorem derivable_iff (h : RankedDefaults rs rank) (hk : Search.bound rank g ≤ k) :
    Derivable rs g ↔ ∃ e, resolve rs k g = .found e :=
  Proofs.Bound.derives h hk

/-- Completeness for the exact ordered selection, including all nested factories. -/
theorem resolve_iff (h : RankedDefaults rs rank) (hk : Search.bound rank g ≤ k) :
    resolve rs k g = .found p ↔ Selected rs p :=
  Classes.resolve_iff (h.decides hk)

/-- A parameter leaf still requires a dictionary in the caller's environment. -/
theorem synth_iff {d} {Γ : Ctx n d} {env : Given F Γ} {t : Term F Γ g.dict}
    (h : RankedDefaults rs rank) (hk : Search.bound rank g ≤ k) :
    synth rs k env g = some t ↔ ∃ p, Selected rs p ∧ Builds env p t :=
  Classes.synth_iff (h.decides hk)

/-- Registration only searches the preceding table. The new default may
itself break the ranking for future calls. -/
theorem registers (h : RankedDefaults rs rank) (r : Entry F)
    (hk : Search.bound rank (r.result Ty.param) ≤ k) :
    let prior := overlapTable rs r.profile
    let head := r.result Ty.param
    ∃ old, register rs k r = some (r :: rs, old) ∧
      ((¬ Derivable prior head ∧ old = none) ∨ ∃ e : Evidence F head,
        Selected prior e ∧ old = e.root.filter (fun q => !q.profile.isDefault)) :=
  Proofs.Bound.registers h r hk

end RankedDefaults

/-- A first candidate whose first prerequisite repeats the rigid goal
blocks every later alternative, at every depth. -/
theorem resolve_self_prerequisite (r : Entry F) (σ : r.Args n) (he : r.result σ = g)
    (hn : isParam g.arg = false) (hp : 0 < r.profile.spec.needs.length)
    (cycle : r.premise σ ⟨0, hp⟩ = g) (k : Nat) :
    resolve (r :: rs) k g = .exhausted :=
  Proofs.Bound.blocked r σ he hn hp cycle k

namespace Grouping

variable {keys : List (Entry (Grouping.origins F))}

theorem Table.ranked (h : Table rs keys) (hr : RankedDefaults rs rank) :
    RankedDefaults keys rank :=
  Classes.Proofs.Bound.indexed_ranked h hr

/-- Arity-sensitive search decides finite derivability on the indexed table.
The bound uses the source key, before erasure. -/
theorem Table.choose_isSome (h : Table rs keys) (hr : RankedDefaults rs rank) (hk : Search.bound rank g ≤ k) :
    (choose rs k (carrier g) g.arg).isSome ↔ Derivable keys g :=
  Classes.Proofs.Bound.choose_isSome h hr hk

/-- The caller gets exactly the original factory tree at the Core type. -/
theorem Choice.complete {shape} (h : Choice rs shape p) (hr : RankedDefaults rs rank)
    (hk : Search.bound rank ⟨g.cls, shape⟩ ≤ k) :
    choose rs k g shape = some ⟨p, h⟩ :=
  Classes.Proofs.Bound.choose_complete h hr hk

end Grouping
end Silmaril.Logic.Lem.Classes
