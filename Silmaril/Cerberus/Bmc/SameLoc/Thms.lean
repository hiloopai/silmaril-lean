module

public import Silmaril.Cerberus.Bmc.SameLoc.Defs
import Silmaril.Proofs.Cerberus.Bmc.SameLoc.Correctness

public section

namespace Silmaril.Cerberus.Bmc.SameLoc

open BaseWitness Cat

variable {n : Nat}

/-- The single-field datatype equality tests the whole evaluated address. -/
theorem address_eq_iff (x y : Address) : x = y ↔ x.index = y.index := by
  cases x; cases y; simp

theorem checkPair_iff (a b : Kind) (x y : Span) (loc : Bool) :
    checkPair a b x y loc = true ↔ Equations a b x y loc :=
  Proofs.Cerberus.Bmc.SameLoc.checkPair_iff a b x y loc

theorem check_iff (kind : Fin n → Kind) (span : Fin n → Span) (loc : Matrix n) :
    check kind span loc = true ↔
      ∀ a b, Equations (kind a) (kind b) (span a) (span b) (loc a b) :=
  Proofs.Cerberus.Bmc.SameLoc.check_iff kind span loc

/-- The complement of `Covered` is precisely `not_related` on the finite
vertex universe (one vertex per source action ID). -/
theorem covered_iff (kind : Fin n → Kind) (a b : Fin n) :
    let rs := (vertices n).filter fun i => (kind i).isRead
    let ws := (vertices n).filter fun i => (kind i).isWrite
    let pairs := fun (xs ys : List (Fin n)) => xs.flatMap fun x => ys.map fun y => (x, y)
    Covered (kind a) (kind b) ↔
      (a, b) ∈ pairs rs rs ++ pairs ws ws ++ pairs ws rs ++ pairs rs ws :=
  Proofs.Cerberus.Bmc.SameLoc.covered_iff kind a b

/-- The constructed matrix is exactly the solution when the equations admit one. -/
theorem build_eq_some_iff (kind : Fin n → Kind) (span : Fin n → Span) (loc : Matrix n) :
    build kind span = some loc ↔
      ∀ a b, Equations (kind a) (kind b) (span a) (span b) (loc a b) :=
  Proofs.Cerberus.Bmc.SameLoc.build_eq_some_iff kind span loc

theorem checkWitness_iff (w : Witness n) (span : Fin n → Span) :
    checkWitness w span = true ↔
      ∀ a b, Equations (w.kind a) (w.kind b) (span a) (span b) (w.sameLoc a b) :=
  check_iff w.kind span w.sameLoc

theorem buildCandidate_sound (c out : ConcreteRC11.Candidate n) (span : Fin n → Span)
    (h : buildCandidate c span = some out) :
    out.event = c.event ∧ checkWitness out.witness span = true :=
  Proofs.Cerberus.Bmc.SameLoc.buildCandidate_sound c out span h

end Silmaril.Cerberus.Bmc.SameLoc
