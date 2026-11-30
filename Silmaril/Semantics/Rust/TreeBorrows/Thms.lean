module

public import Silmaril.Semantics.Rust.TreeBorrows.Defs

public section

/-!
# Tree Borrows local transition theorems

Kernel-checked characterizations of `accessRelation` (§2.1) and the error (`E`) edges of
`transition` (Fig. 1). Executable trace replay checks live in
`Silmaril.Semantics.Rust.TreeBorrows.Checks`.
-/

namespace Silmaril.Semantics.Rust.TreeBorrows

/-- Prefixes are exactly the tags to which an access is local (§2.1). -/
theorem accessRelation_eq_local_iff (node via : Tag) :
    accessRelation node via = .local ↔ node <+: via := by
  simp [accessRelation]

/-- The edges to `E` in the restricted Fig. 1 table are exactly the local accesses
on a disabled node and the local writes on a frozen node. -/
theorem transition_eq_none_iff (relation : AccessRelation) (access : Access)
    (permission : Permission) :
    transition relation access permission = none ↔
      relation = .local ∧ (permission = .disabled ∨ (permission = .frozen ∧ access = .write)) := by
  cases relation <;> cases access <;> cases permission <;> decide

end Silmaril.Semantics.Rust.TreeBorrows
