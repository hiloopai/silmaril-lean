module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Thms

/-!
# Conformance predicate checks

Mechanically verified properties of the generic conformance predicates.
These are kernel-checked structural facts, independent of any evaluation
semantics.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance.Checks

-- Agreement fields project to their components.
example {DB Query Result : Type*}
    {domain : Domain DB Query} {impl spec : QueryRel DB Query Result}
    (h : Agreement domain impl spec) :
    Soundness domain impl spec := agreement_implies_soundness h

example {DB Query Result : Type*}
    {domain : Domain DB Query} {impl spec : QueryRel DB Query Result}
    (h : Agreement domain impl spec) :
    Completeness domain impl spec := agreement_implies_completeness h

end Silmaril.SQLite.Relational.Conformance.Checks
