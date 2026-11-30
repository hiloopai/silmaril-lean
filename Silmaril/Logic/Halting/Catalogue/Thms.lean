module

public import Silmaril.Logic.Halting.Catalogue.Defs
public import Silmaril.Logic.Halting.Thms

@[expose] public section

namespace Silmaril.Logic.Halting.Catalogue

universe i u v

variable {Index : Type i} {F : Index → Format.{u, v}} {p q r : Point F}

theorem BoundedWitness.halts {n : Nat} (evidence : BoundedWitness p n) : p.Halts :=
  Computation.halts_of_accepts evidence.accepts

theorem Point.haltsWithin_mono {n m : Nat} (h : p.HaltsWithin n) (hm : n ≤ m) :
    p.HaltsWithin m :=
  h.elim fun e => ⟨⟨e.witness, e.accepts, Nat.le_trans e.within hm⟩⟩

theorem Point.halts_iff_exists_within : p.Halts ↔ ∃ n, p.HaltsWithin n :=
  ⟨fun ⟨w, hw⟩ => ⟨(F p.format).cost p.problem w, ⟨⟨w, hw, Nat.le_refl _⟩⟩⟩,
    fun ⟨_, ⟨e⟩⟩ => e.halts⟩

theorem Point.Implies.refl (p : Point F) : p.Implies p := fun h => h

theorem Point.Implies.trans (hpq : p.Implies q) (hqr : q.Implies r) : p.Implies r :=
  fun h => hqr (hpq h)

theorem Point.Implies.nonhalting (h : p.Implies q) (hn : ¬ q.Halts) : ¬ p.Halts :=
  fun hp => hn (h hp)

theorem Point.Equivalent.refl (p : Point F) : p.Equivalent p := Iff.rfl

theorem Point.Equivalent.symm (h : p.Equivalent q) : q.Equivalent p :=
  Iff.symm h

theorem Point.Equivalent.trans (hpq : p.Equivalent q) (hqr : q.Equivalent r) :
    p.Equivalent r := Iff.trans hpq hqr

/-- Compose the translations in the order in which the bounds are transported. -/
def BoundMap.comp (pq : BoundMap p q) (qr : BoundMap q r) : BoundMap p r where
  translate n := qr.translate (pq.translate n)
  sound n h := qr.sound _ (pq.sound n h)

theorem BoundMap.implies (b : BoundMap p q) : p.Implies q := by
  intro h
  obtain ⟨n, hn⟩ := Point.halts_iff_exists_within.mp h
  exact Point.halts_iff_exists_within.mpr ⟨b.translate n, b.sound n hn⟩

/-- Same-budget preservation is a bound map with the identity translation. -/
def Point.SameBounds.forward (h : p.SameBounds q) : BoundMap p q :=
  ⟨id, fun n => (h n).mp⟩

/-- Same-budget reflection is a bound map in the reverse direction. -/
def Point.SameBounds.backward (h : p.SameBounds q) : BoundMap q p :=
  ⟨id, fun n => (h n).mpr⟩

theorem Point.SameBounds.equivalent (h : p.SameBounds q) : p.Equivalent q :=
  ⟨h.forward.implies, h.backward.implies⟩

/-- Compose two catalogue edges. A direction retains a bound map when both links supply one. -/
def Edge.trans : Edge p q → Edge q r → Edge p r
  | .implication pq bpq, .implication qr bqr =>
    .implication (pq.trans qr) (bpq.bind fun b => bqr.map b.comp)
  | .implication pq bpq, .equivalence qr bqr _ =>
    .implication (pq.trans (Iff.mp qr)) (bpq.bind fun b => bqr.map b.comp)
  | .equivalence pq bpq _, .implication qr bqr =>
    .implication (Point.Implies.trans (Iff.mp pq) qr) (bpq.bind fun b => bqr.map b.comp)
  | .equivalence pq bpq bqp, .equivalence qr bqr brq =>
    .equivalence (Point.Equivalent.trans pq qr)
      (bpq.bind fun b => bqr.map b.comp) (brq.bind fun b => bqp.map b.comp)

end Silmaril.Logic.Halting.Catalogue
