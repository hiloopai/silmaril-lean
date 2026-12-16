module

public import Silmaril.SSA.RARelease.Overwrite.Defs
import Silmaril.Proofs.SSA.RARelease.Overwrite.Separation

/-!
# Overwrite elimination requires Absorb

See [the comparison](../../../../docs/projects/compilers/ssa-v2/comparisons/ra-overwrite.md).
-/

@[expose] public section

namespace SSA.RARelease.Overwrite

open Nom RADKL Traces
variable {n : ℕ} {V X Y : Type} {s t : Trace n V} {i : Fin n} {v w : V}
  {P Q : Traces.Beh n V X} {F G : X → Traces.Beh n V Y}

/-- Compositional closure really is least closure under all ten rules. -/
theorem redundant (P : Traces.Beh n V X) :
    Traces.Close All (Traces.Close Rule P) = Traces.Close All P := Proofs.redundant P

theorem seq_mono (inc : Incl P Q) (fg : ∀ x, Incl (F x) (G x)) :
    Incl (seq P F) (seq Q G) := (inc.bind fg).close

/-- §9.5(a). Eliminating the first of two same-key releases is valid
in the compositional abstract model, even with interference. -/
theorem absorb (i : Fin n) (v w : V) : Incl (write i w) (twice i v w) :=
  Proofs.absorb i v w

/-- The seven generating and concrete rules preserve local publication count. -/
theorem rule_count (r : Rule s t) (ok : s.Valid) : localCount s = localCount t :=
  Proofs.rule_count r ok

/-- Among all ten rules on valid traces, precisely Absorb decreases it. -/
theorem decrease_iff (step : All s t) (a : s.Valid) (b : t.Valid) :
    localCount t < localCount s ↔ Absorption s t := Proofs.decrease_iff step a b

theorem bind_count {y} (tr : Traces.bind P F t y) :
    ∃ s u x, P s x ∧ F x u y ∧ localCount t = localCount s + localCount u := Proofs.bind_count tr

theorem store_count (st : store i v t ()) : localCount t = 1 := Proofs.store_count st

theorem releases_count {ws : List (Fin n × V)} {r x : X} (tr : releases r ws t x) :
    localCount t = ws.length := Proofs.releases_count tr

/-- Disjoint concrete denotations, even for equal payloads. -/
theorem disjoint (st : store i w t ()) : ¬ Traces.bind (store i v) (fun _ => store i w) t () :=
  Proofs.disjoint st

/-- Even allowing Tighten and Dilute at every point cannot recover the
concrete single-write trace. -/
theorem necessary (st : store i w t ()) : ¬ twiceWithout i v w t () := Proofs.necessary st

variable [Nominal ℕ V] [Nominal ℕ X] {h : RA.WStore ℕ V} {p q : List (Fin n × V)} {x y : X}

/-- A single shared nominal outcome identifies the lists and results. -/
theorem common {o} (a : (raW ℕ V).ExitsTo (emit x p) h o) (b : (raW ℕ V).ExitsTo (emit y q) h o) :
    p = q ∧ x = y := Proofs.common a b

theorem exact_iff (ok : h ∈ compatible n V) :
    (raW ℕ V).RefAt (emit x p) (emit y q) h ↔ p = q ∧ x = y := Proofs.exact_iff ok

/-- The precondition can be larger than the compatible domain. It need
only admit one compatible part. No finite-payload assumption is needed. -/
theorem framed_iff {pre : Set (RA.WStore ℕ V)} (ok : ∃ h ∈ pre, h ∈ compatible n V) :
    (raW ℕ V).Refines (emit x p) (emit y q) pre ↔ p = q ∧ x = y := Proofs.framed_iff ok

/-- Closed separation for every location and both payloads. No initial
state, context or trace is an extra premise. -/
theorem separation (i : Fin n) (v w : V) :
    Incl (write i w) (twice i v w) ∧
    ¬ Incl (store i w) (Traces.bind (store i v) fun _ => store i w) ∧
    ¬ Incl (Traces.Close Without (store i w)) (twiceWithout i v w) ∧
    ¬ (raW ℕ V).Refines (emit () [(i, w)]) (emit () [(i, v), (i, w)]) (compatible n V) :=
  Proofs.separation i v w

end SSA.RARelease.Overwrite
