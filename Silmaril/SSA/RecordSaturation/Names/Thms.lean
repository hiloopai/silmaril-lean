module

public import Silmaril.SSA.RecordSaturation.Names.Defs
public import Silmaril.SSA.RecordSaturation.Single.Thms
import Silmaril.Proofs.SSA.RecordSaturation.Names

/-! # The remaining inputs of the one-entry existential equation -/

public section

namespace SSA.RecordSaturation

open Ref SSA.Std HeapTypicality BaseRuleRepair

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
    {A Y : sig.Ty} {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
    {φ : Fx} {t u : RTm (model N) Γ l (.lab (.arr A))}

/-- Given the original premise, it is necessary and sufficient to check
the final equation on the remaining environment-argument pairs. Keep
*all* their heaps. A split depending on the heap need not be observable. -/
theorem residual_iff (d : Der (specs N) (effects N) (.eqLab L.wk t.wk u.wk (.arr A P φ))) :
    Der (specs N) (effects N) (.eqLab L t u (.arr A (hidden P) φ)) ↔
      Der (specs N) (effects N) (.eqLab L t u (.arr A (residual P) .none)) :=
  Proofs.residual_iff d

/-- For each input, a smaller admitted footprint with a possibly
different witness supplying the argument's missing names suffices. -/
theorem ex_of_visible (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk (.arr A P φ))
    (h : (hidden P).Entails ((hidden (visible P)).star .top)) :
    TypedEquation (specs N) (effects N) L t u (.arr A (hidden P) φ) :=
  ⟨Proofs.ex_typed d.left, Proofs.ex_typed d.right,
    of_framed (Proofs.ex_typed d.left) (Proofs.ex_typed d.right)
      (Proofs.on_visible d.equation) (fun γ x => h (γ, x))⟩

end SSA.RecordSaturation
