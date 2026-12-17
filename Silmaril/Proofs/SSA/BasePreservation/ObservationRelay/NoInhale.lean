module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Defs
public import Silmaril.SSA.SpawnLaws.Image.Thms

/-! Staging removes all observation footprint checks if there is no inhale
and the pass is allowed through allocation. -/

public section
namespace SSA.BasePreservation.ObservationRelay.Proofs
open Ref SSA.Std ProtectedNames Silmaril.SSA.SpawnLaws

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {i : sig.CTy}

theorem noInhale (u : RTm (model N) Γ l i) : NoInhale u → Relayed true (relay true u) := by
  induction u with
  | observe _ _ _ h => exact fun v => ⟨h v, Or.inr (.direct _), trivial⟩
  | op f _ _ h => cases f <;> exact h
  | pair _ _ a b | fix _ _ a b | slet _ _ a b | case _ _ _ a b =>
    exact fun v => ⟨a v.1, b v.2⟩
  | inhale => exact False.elim
  | par => exact fun _ => trivial
  | _ => first | assumption | exact id

end SSA.BasePreservation.ObservationRelay.Proofs
