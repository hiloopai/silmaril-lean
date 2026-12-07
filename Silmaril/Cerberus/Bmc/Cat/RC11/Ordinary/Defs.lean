module

public import Silmaril.Cerberus.Bmc.Cat.RC11.CoherenceSupport.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.Cat.RC11

open SimpleExpr in
def atomicityTwo {n : Nat} (η : Env n) : Matrix n :=
  ((seq (.ref (matrix η "fr")) (.ref (matrix η "mo"))).eval η id).guard η.active

/-- The three irreflexivity and two acyclicity judgements of the pinned
program's ordinary constraints, with source-active endpoints and pivots.
This excludes the separate `race` flag. -/
structure OrdinaryChecks {n : Nat} (η : Env n) : Prop where
  coherence : ∀ a, ¬ (RC11.coherence η).Holds a a
  atomic1 : ∀ a, ¬ ((matrix η "eco").guard η.active).Holds a a
  atomic2 : ∀ a, ¬ (atomicityTwo η).Holds a a
  sc : ∀ a, ¬ Relation.TransGen ((matrix η "psc").guard η.active).Holds a a
  sbRf : ∀ a, ¬ Relation.TransGen (RC11.sbRf η).Holds a a

end Silmaril.Cerberus.Bmc.Cat.RC11
