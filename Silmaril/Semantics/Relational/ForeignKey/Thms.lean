module

public import Silmaril.Semantics.Relational.ForeignKey.Defs
import Silmaril.Proofs.Semantics.Relational.ForeignKey.Count

public section

namespace Silmaril.Relational.ForeignKey

namespace Relation

variable {C P K : Type} (r : Relation C P K)

theorem ok_iff (ps : List P) (c : C) : r.ok ps c = true ↔ r.Satisfied ps c :=
  Proofs.Relational.ForeignKey.ok_iff r ps c

theorem empty_parent (c : C) : r.Satisfied [] c ↔ r.Exempt c := by
  simp [Satisfied]

theorem mem_violations (cs : List C) (ps : List P) (c : C) :
    c ∈ r.violations cs ps ↔ c ∈ cs ∧ ¬r.Satisfied ps c := by
  simp [violations, ← ok_iff]

theorem count_zero_iff (cs : List C) (ps : List P) :
    r.count cs ps = 0 ↔ r.Holds cs ps :=
  Proofs.Relational.ForeignKey.count_zero_iff r cs ps

theorem count_cons_child (cs : List C) (ps : List P) (c : C) :
    r.count (c :: cs) ps = r.count cs ps + if r.ok ps c then 0 else 1 :=
  Proofs.Relational.ForeignKey.count_cons_child r cs ps c

theorem count_cons_parent (cs : List C) (ps : List P) (p : P) :
    r.count cs (p :: ps) + r.repairs cs ps p = r.count cs ps :=
  Proofs.Relational.ForeignKey.count_cons_parent r cs ps p

/-- If no existing parent can witness a child referencing the added key,
the repair count is exactly the number of referencing children. -/
theorem repairs_eq_references (cs : List C) (ps : List P) (p : P)
    (unique : ∀ c ∈ cs, r.references c p = true → ∀ q ∈ ps, r.witness c q = false) :
    r.repairs cs ps p = (cs.filter fun c => r.references c p).length :=
  Proofs.Relational.ForeignKey.repairs_eq_references r cs ps p unique

end Relation

theorem total_zero_iff {DB : Type} (edges : List (Edge DB)) (d : DB) :
    total edges d = 0 ↔ Valid edges d :=
  Proofs.Relational.ForeignKey.total_zero_iff edges d

end Silmaril.Relational.ForeignKey
