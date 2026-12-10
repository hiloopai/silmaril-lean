module

public import Silmaril.Logic.HOL4.FromLem.Basic.Thms
public import Silmaril.Logic.Lem.Library.Basic.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Product

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Basic.Product

private theorem by_heq {X Y P U V : Type} (hx : X = U) (hy : Y = V) (hp : P = (X × Y))
    (s : (X → X → Bool) → (Y → Y → Bool) → P → P → Bool)
    (t : (U → U → Bool) → (V → V → Bool) → U × V → U × V → Bool)
    (hs : ∀ f g p q, s f g p q = true ↔
      f (cast hp p).1 (cast hp q).1 = true ∧ g (cast hp p).2 (cast hp q).2 = true)
    (ht : ∀ f g p q, t f g p q = true ↔ f p.1 q.1 = true ∧ g p.2 q.2 = true) :
    HEq s t := by
  subst U; subst V; subst P
  apply heq_of_eq
  funext f g p q
  exact Bool.eq_iff_iff.mpr ((hs f g p q).trans (ht f g p q).symm)

variable {O : TypeOps} {L : Library O} {H : Families O} {T : Lem.Core.TypeModel}
  (std : Standard L H) {n : Nat} (σ : Fin n → Ty O 0) (a b : Lem.Core.Ty n)

theorem by_agrees
    (t : @Lem.Core.Val _ T (fun i => (Lem.Core.args₂ a b i).denote (params H σ))
      Lem.Library.Basic.Op.pairBy.scheme.body)
    (ht : Lem.Library.Basic.Op.pairBy.Law _ t) :
    HEq ((byT L ((ty L a).subst σ) ((ty L b).subst σ)).closed (model std)) t := by
  let A := (ty L a).subst σ
  let B := (ty L b).subst σ
  refine by_heq (value_ty std σ a) (value_ty std σ b) (carrier A B std)
    ((byT L A B).closed (model std)) t ?_ ht
  intro f g p q
  exact by_true (N := model std) A B f g p q

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic
