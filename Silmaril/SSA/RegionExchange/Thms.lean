module

public import Silmaril.SSA.RegionExchange.Defs
import Silmaril.Proofs.SSA.RegionExchange.Laws
import Silmaril.Proofs.SSA.RegionExchange.Schema

/-! # Neel Krishnaswami's commute-regions rule (§4.8)

New proof for the powerset calculus with the full predicate meta-logic.
The equality judgement disables the optional extensionality rule.
-/

@[expose] public section

namespace Silmaril.SSA.RegionExchange

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ : Ctx S} {L : S.LTy} {A B : S.Ty}
    {r : Reg S Γ (.arr A)} {s : Reg S Γ (.arr B)} {k : Reg S (B :: A :: Γ) L}

/-- Only the ordered-pair instance of §4.7 is needed. Both orders are
derivably typed from the instruction contracts. -/
theorem primitive_of_schema {f g : S.EOp}
    (law : ∀ a b (e : (C.contract f a).Ghost) (d : (C.contract g b).Ghost),
      G ⟨calls f g, ((.unit, a), b), .unit⟩ ⟨reversed f g, ((.unit, a), b), .unit⟩
        (star ((C.contract f a).pre e) ((C.contract g b).pre d))) : Primitive C G f g :=
  Proofs.primitive_of_schema law

/-- Exchange at a fixed input. Structural frames can also be eliminated
from the resulting equation with `Spec.eq_remove_frame`. -/
theorem exchange_at {γ : C.Env Γ} {U V F : Set H}
    {J : Post H (C.Exit (.arr A))} {D : Post H (C.Exit (.arr B))} {Q : Post H (C.Exit L)}
    (ind : ∀ f ∈ uses r, ∀ g ∈ uses s, Primitive C G f g)
    (dr : C.Der true r γ .unit U J) (ds : C.Der true s γ .unit V D)
    (dk : ∀ a b, C.Der true k ((γ, a), b) .unit (star (star (J a) (D b)) F) Q) :
    C.EqDer G false true ⟨first r s k, γ, .unit⟩ ⟨second r s k, γ, .unit⟩
      (star (star U V) F) Q :=
  Proofs.exchange_at ind dr ds dk

/-- The two regions may use arbitrary nested loops. Only cross-region
pairs of instruction kinds need commute. The continuation is unrestricted. -/
theorem exchange {U V : C.Refine Γ .reg} {F : C.Env Γ → Set H}
    {J : C.Refine Γ (.lab (.arr A))} {D : C.Refine Γ (.lab (.arr B))}
    {Q : C.Refine Γ (.lab L)}
    (ind : ∀ f ∈ uses r, ∀ g ∈ uses s, Primitive C G f g)
    (dr : C.Typed r U J) (ds : C.Typed s V D)
    (dk : C.Typed k
      (fun p _ => star (star (J p.1.1 p.1.2) (D p.1.1 p.2)) (F p.1.1)) (fun p => Q p.1.1)) :
    C.Proves G false (first r s k) (second r s k)
      (fun γ x => star (star (U γ x) (V γ x)) (F γ)) Q :=
  fun γ _ => exchange_at ind (dr γ .unit) (ds γ .unit) (fun a b => dk ((γ, a), b) .unit)

end Silmaril.SSA.RegionExchange
