module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Joint.Values

/-! # Coherence of the numerical tables, including open function values -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Core Standard.VerifiedTargets.Emitted
variable {isa : Bool} {a : Ty 0} {p : Row}

theorem symbol_unique {s t : Ref F 0} (h : name s = name t) (g : s.type = t.type) : s = t :=
  Proofs.symbol_unique h g

/-- Exact serialization of the relocated tree, with no constants
interpreted by the completion at a missing key. -/
theorem Row.exact {v} (e : p.term? isa a = some v) :
    p.fields = p.fields.take 4 ++ typeFields a ++ bodyFields ⟨name,[]⟩ v.erase ∧
      ∀ r ∈ Lem.ToHOL.refs v, (Joint.value? isa (name r) r.type).isSome :=
  Proofs.fields e

theorem Row.value_eq (p : Row) :
    p.value? isa a = (read (p.reader.imports isa) (p.fields.take 4) a p.fields).map
      (fun t => letI := Native.D; t.value (p.reader.original isa) Fin.elim0) :=
  Proofs.read_value p

theorem Row.truth {p : Row} {b : Bool}
    (h : (p.reader.imports isa).truth? (p.reader.original isa) p.fields = some b) :
    p.value? isa .bool = some b := p.value_eq.trans h

variable {t ss k} {d : Standard.Linked t ss}

/-- Agreement with the body in its preceding source world. No
assertion, positive or negative, is an input to the comparison. -/
theorem Compared.origin (o : Compared d k p) (q : Shallow.NamedClaim d.development k) :
    p.value? (t == .isabelle) .bool =
      some (@Term.value _ q.claim.origin.types _ _ q.claim.origin.runtime q.claim.checked.term Fin.elim0) := by
  obtain ⟨v,e⟩ := Proofs.source o
  rw [Option.some.inj (v.found.symm.trans q.found),Elaboration.Claim.run_origin] at e; exact e

theorem open_eq (c : Claim) {xs} (e : Native.readOpen c xs = some (Native.raw c)) :
    (Row.mk .projection xs).value? false openTy = some (c.test 0) := Proofs.open_eq c e

/-- Different reciprocals at zero cannot realize the same full
HOL4 division constant, even when the recorded claims agree. -/
theorem common_inverse (z : Rat) :
    Rational.divide Standard.holNumbers z = Rational.divide Standard.holNumbers (0 : Rat) ↔ z = 0 :=
  Proofs.common_inverse z

/-- The comparison checks the order and multiplicity of the selected source keys. -/
theorem check_ordered {b ps} (ok : check d b ps) :
    (Batch.keys d Batch.numerical).Nodup ∧ List.Forall₂ (Compared d) (Batch.keys d Batch.numerical) ps :=
  Proofs.check_ordered ok

/-- Conversely, every emitted row has a named source claim of the same value. -/
theorem check_named {b ps p} (ok : check d b ps) (hit : p ∈ ps) :
    ∃ k ∈ Batch.keys d Batch.numerical, ∃ q : Shallow.NamedClaim d.development k,
      Compared d k p ∧ p.value? (t == .isabelle) .bool = some (original q.claim) :=
  Proofs.check_named ok hit

/-- Recover the original job, installed functions and exact native term for
a reconstruction row. The fourth field distinguishes the two claims. -/
theorem check_projection {b ps xs c} (ok : check d b ps)
    (hit : Row.mk .projection xs ∈ ps) (label : xs[3]? = some c.label) :
    Nonempty (Paired d c xs) :=
  Proofs.check_projection ok hit label

theorem covers {b ps} (ok : check d b ps) {q : Elaboration.Claim d.development.world}
    (hq : q ∈ d.development.claims) (num : Batch.numerical q.key) :
    d.development.claim? q.key = some q ∧ ∃ p ∈ ps, Compared d q.key p :=
  Proofs.covers ok hq num

def Verified (d : Standard.Linked t ss) (ps : List Row) : Prop :=
  ∀ q ∈ d.development.claims, Batch.numerical q.key →
    original q = true ∧ ∃ p ∈ ps, Compared d q.key p

theorem verified {b ps} (ok : check d b ps)
    (reads : ∀ p ∈ ps, p.value? (t == .isabelle) .bool = some true) : Verified d ps := by
  intro q hq num
  obtain ⟨e,p,h,c⟩ := covers ok hq num
  exact ⟨Option.some.inj ((c.origin ⟨q,e⟩).symm.trans (reads p h)),p,h,c⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
