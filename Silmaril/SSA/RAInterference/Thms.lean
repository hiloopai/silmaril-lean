module

public import Silmaril.SSA.RAInterference.Defs
import Silmaril.Proofs.SSA.RAInterference.Necessity
import Silmaril.Proofs.SSA.RAInterference.Sufficiency

/-! New results on Krishnaswami's *ssa-v2* §9.5 comparison with DKL. -/

@[expose] public section

namespace SSA.RAInterference

open RADKL RARelease.Sequence

variable {n : ℕ} {V X : Type} {t : Trace n V} {x : X} {p q : Prog n V X}

/-- All concrete rewrites, even those internal to a primitive or bind,
admit an ordered placement of the program's actions. -/
theorem placed_of_concrete (tr : p.concrete t x) :
    t.Valid ∧ Placed t.last x p t.first t.steps := Proofs.necessary tr

/-- Exact test for closed concrete membership on arbitrary chronicles. -/
theorem concrete_iff : p.concrete t x ↔ t.Valid ∧ Placed t.last x p t.first t.steps :=
  ⟨placed_of_concrete, fun h => Proofs.sufficient h.2 h.1⟩

/-- A necessary and sufficient test for inclusion on a fixed vocabulary. -/
theorem concrete_incl_iff : RARelease.Traces.Incl p.concrete q.concrete ↔
    ∀ (t : Trace n V) x, t.Valid →
      Placed t.last x p t.first t.steps → Placed t.last x q t.first t.steps :=
  ⟨fun inc t x v l => (placed_of_concrete (inc t x (concrete_iff.mpr ⟨v, l⟩))).2,
    fun h t x tr => let ⟨v, l⟩ := placed_of_concrete tr; concrete_iff.mpr ⟨v, h t x v l⟩⟩

end SSA.RAInterference
