module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.Soundness

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd

universe u

/-- Exact fact reuse, including assertions certified by subproofs, and rule
applications establish the denoted judgment in every interpretation. The
certificate holds expanded-term equalities only, so a leaf's `DEF` list and
its folded views restrict which certificates are built but are not premises
of this theorem. -/
public theorem ExactCertificate.sound {V : Type u} {obligation : Obligation}
    (certificate : ExactCertificate obligation) (model : Interpretation V) :
    obligation.Valid model :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.exact_sound certificate model

/-- A successful standalone check establishes the obligation's denoted judgment. -/
public theorem Obligation.checkExact_sound {V : Type u} {obligation : Obligation}
    (checked : obligation.checkExact.isSome) (model : Interpretation V) :
    obligation.Valid model :=
  (obligation.checkExact.get checked).sound model

/-- Every certified entry of the declaration-order check satisfies its denoted judgment. -/
public theorem Context.checkExact_sound {V : Type u} (context : Context)
    (model : Interpretation V) :
    ∀ entry ∈ context.checkExact, entry.2.isSome → entry.1.Valid model :=
  fun entry _ checked => (entry.2.get checked).sound model

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd
