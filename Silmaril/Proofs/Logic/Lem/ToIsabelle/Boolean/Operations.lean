module

public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Defs

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean.Proofs

open HOLLight
open Library.Boolean (Binary Op)
open Isabelle.HOL.Native (typedAnd evalAnd conj_eq)

universe u

variable {sig : Signature} {Γ : List Ty} {p q : Tm}

theorem typedBinary (b : Binary) (hp : HasType sig Γ p .bool) (hq : HasType sig Γ q .bool) :
    HasType sig Γ (binary b p q) .bool := by
  cases b with
  | conj => exact typedAnd hp hq
  | disj => exact hp.disj hq
  | imp => exact hp.imp hq
  | equiv => exact .equal trivial hp hq
  | xor => exact (HasType.equal hp.wf hp hq).neg

variable {M : Model.{u} sig} {ρ : TypeValuation.{u}} {ν : FreeEnv M ρ}
  {η : BoundEnv M ρ Γ} {x y : Bool}

theorem evalNeg (hp : Eval M ρ ν η p .bool (.up x)) :
    Eval M ρ ν η (.neg p) .bool (.up (!x)) := by
  have eq : Carrier.neg (.up x) = ULift.up.{u} (!x) :=
    Carrier.bool_ext <| (Carrier.truth_neg _).trans (by cases x <;> simp [Carrier.Truth])
  exact eq ▸ hp.neg

theorem evalBinary (b : Binary) (hp : Eval M ρ ν η p .bool (.up x))
    (hq : Eval M ρ ν η q .bool (.up y)) :
    Eval M ρ ν η (binary b p q) .bool (.up ((Op.bin b).result x y)) := by
  have he : Eval M ρ ν η (.equal .bool p q) .bool (.up (x == y)) := by
    have eq : Carrier.eq Carrier.bool (.up x) (.up y) = ULift.up.{u} (x == y) :=
      Carrier.bool_ext <| (Carrier.truth_eq _ _).trans (by simp [Carrier.Truth])
    exact eq ▸ hp.equal hq
  cases b with
  | equiv => exact he
  | xor => exact evalNeg he
  | conj =>
    have eq : Isabelle.HOL.Native.conj (.up x) (.up y) = ULift.up.{u} (x && y) :=
      (conj_eq _ _).trans <| Carrier.bool_ext <| (Carrier.truth_conj _ _).trans
        (by simp [Carrier.Truth])
    exact eq ▸ evalAnd hp hq
  | disj =>
    have eq : Carrier.disj (.up x) (.up y) = ULift.up.{u} (x || y) :=
      Carrier.bool_ext <| (Carrier.truth_disj _ _).trans (by simp [Carrier.Truth])
    exact eq ▸ hp.disj hq
  | imp =>
    have eq : Carrier.imp (.up x) (.up y) = ULift.up.{u} (!x || y) :=
      Carrier.bool_ext <| (Carrier.truth_imp _ _).trans (by cases x <;> simp [Carrier.Truth])
    exact eq ▸ hp.imp hq

end Silmaril.Logic.Lem.ToIsabelle.Boolean.Proofs
