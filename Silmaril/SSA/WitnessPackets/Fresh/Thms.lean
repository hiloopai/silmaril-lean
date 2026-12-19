module

public import Silmaril.SSA.WitnessPackets.Fresh.Defs
public import Silmaril.SSA.WitnessViews.Keyed.Thms
import Silmaril.Proofs.SSA.WitnessPackets.FreshBound
import Silmaril.Proofs.SSA.WitnessPackets.FreshHide

/-! # Hiding a witness that supplies fresh names

Independent extension of Neel Krishnaswami's *ssa-v2*, base §4.11.
See `NOTICES/KrishnaswamiSSA`. These results use the original five
contracts and standard effects. `withTable` admits additional region equations. -/

public section
namespace SSA.WitnessPackets.Fresh
open Ref SSA.Std Nom HeapTypicality RecordSaturation BaseRuleRepair
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y Z : sig.Ty}
    {P : Assn (model N) (A :: Y :: Γ)} {l : sig.LTy} {L : LTyR (model N) Γ l}
    {t u : RTm (model N) Γ l (.lab (.arr A))} {φ : Fx}

/-- Exact criterion for carrying the exceptions with one proof-only value.
The bound is uniform over the inputs. -/
theorem enough_iff :
    (∃ Z, Enough P Z) ↔ Outside P ∧
      ∃ n, ∀ γ x w, w ∈ (hidden P).sat (γ, x) → (exceptions P γ x w).card ≤ n :=
  Proofs.enough_iff

/-- The original equation with both partial typings. The proof-only value
is local to the sender and never enters the proof of the given comparison. -/
theorem ex_arrow (c : Code N A) (ok : Enough P Z)
    (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (specs N) (effects N) L t u (.arr A (hidden P) φ) :=
  Proofs.ex_arrow c ok d

/-- The equation itself implies its partial typings at this table. -/
theorem equation (c : Code N A) (ok : Enough P Z)
    (d : Der (specs N) (effects N) (.eqLab L.wk t.wk u.wk (.arr A P φ))) :
    Der (specs N) (effects N) (.eqLab L t u (.arr A (hidden P) φ)) :=
  Proofs.equation c ok d

/-- The client proof and the stoup are unrestricted. Any standard base
argument works with `baseCode`. -/
theorem of_bound (c : Code N A) (out : Outside P) (n : ℕ)
    (h : ∀ γ x w, w ∈ (hidden P).sat (γ, x) → (exceptions P γ x w).card ≤ n)
    (d : Der (specs N) (effects N) (.eqLab L.wk t.wk u.wk (.arr A P φ))) :
    Der (specs N) (effects N) (.eqLab L t u (.arr A (hidden P) φ)) :=
  let ⟨_, ok⟩ := enough_iff.mpr ⟨out, n, h⟩
  equation c ok d

/-- For any of the four base witness sorts the temporary key determines
the supplying witness uniquely. This permits an arbitrary added region
equation table, including the printed heap schemas. Both endpoint
typings of the premise are required. -/
theorem withTable (T : Specs (model N)) {b : SBase} {P : Assn (model N) (A :: .base b :: Γ)}
    (c : Code N A) (ok : Enough P Z)
    (d : TypedEquation (HandlerChains.extended T) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (HandlerChains.extended T) (effects N) L t u (.arr A (hidden P) φ) :=
  Proofs.transfer c T (.inr ⟨b, rfl⟩) ok d

end SSA.WitnessPackets.Fresh
