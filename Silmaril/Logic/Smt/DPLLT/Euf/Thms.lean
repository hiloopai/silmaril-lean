module

public import Silmaril.Logic.Smt.DPLLT.Euf.Defs
import Silmaril.Proofs.Logic.Smt.DPLLT.Euf

public section

namespace Silmaril.Logic.Smt.DPLLT

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}

/-- A collapse among aligned equality atoms justifies learning the trail's blocking clause. -/
theorem valid_blockingClause_of_euf_collapsed (σ : Trail atoms) (atom : atoms.Index → Euf.Atom A)
    (aligned : ∀ l ∈ σ, atoms.formulas[l.atom] = Euf.Atom.toSmt (atom l.atom))
    (conflict : (σ.toEuf atom).Collapsed) : ValidClause atoms σ.blockingClause :=
  Proofs.Logic.Smt.DPLLT.valid_blockingClause_of_euf_collapsed σ atom aligned conflict

end Silmaril.Logic.Smt.DPLLT
