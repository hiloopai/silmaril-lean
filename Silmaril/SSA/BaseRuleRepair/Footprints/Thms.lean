module

public import Silmaril.SSA.BaseRuleRepair.StandardRecords.Thms
public import Silmaril.SSA.BaseStructure.Standard.Footprints.Thms

/-!
# Record equations from checked replacement footprints

Corollaries for Neel Krishnaswami's *ssa-v2*, base §4.11 and theory §1.9.
See `NOTICES/KrishnaswamiSSA`. Work with the five original heap contracts,
standard effects and the empty region axiom table. Each premise carries
its own certificate for weakening through replacement. The argument sorts
and the existential witness may carry names.
-/

public section

namespace SSA.BaseRuleRepair

open Ref SSA.Std BasePreservation.Escape
open BaseStructure.Standard.Footprints (WithFootprints)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model 𝔸) Γ l} {M N : LTyR (model 𝔸) Γ k} {t u : RTm (model 𝔸) Γ l (.lab k)}
  {A : sig.Ty} {B : LTyR (model 𝔸) (A :: Γ) k}

/-- Given the two certified equations, no separation condition on the entry assertions
or further proof under an argument binder is required. -/
theorem meet_footprints (d : WithFootprints (.eqLab L t u M))
    (e : WithFootprints (.eqLab L t u N)) : Proven (.eqLab L t u (M.meet N)) :=
  meet_at_arguments d.der e.der (fun C _ => d.weaken C) (fun C _ => e.weaken C)

/-- Hide a witness absent from the stoup and programs. Only the premise in the
witness context needs a certificate. -/
theorem ex_footprints (d : WithFootprints (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ex_at_arguments d.der (fun C _ => d.weaken C)

end SSA.BaseRuleRepair
