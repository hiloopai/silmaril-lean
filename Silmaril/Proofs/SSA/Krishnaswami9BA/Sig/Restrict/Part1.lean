module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Restrict.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {B B' : Type}

namespace TyDen

variable (f : B → B') (base' : B' → Type)

theorem proof_ofMap_toMap : (A : Ty B) → (a : TyDen (rebase f base') A) →
    ofMap f base' A (toMap f base' A a) = a
  | .base _, _ => rfl
  | .unit, _ => rfl
  | .prod A A', a => Prod.ext (proof_ofMap_toMap A a.1) (proof_ofMap_toMap A' a.2)
  | .zero, a => a.elim
  | .sum A _, .inl a => congrArg Sum.inl (proof_ofMap_toMap A a)
  | .sum _ A', .inr a => congrArg Sum.inr (proof_ofMap_toMap A' a)

theorem proof_toMap_ofMap : (A : Ty B) → (a : TyDen base' (A.map f)) →
    toMap f base' A (ofMap f base' A a) = a
  | .base _, _ => rfl
  | .unit, _ => rfl
  | .prod A A', a => Prod.ext (proof_toMap_ofMap A a.1) (proof_toMap_ofMap A' a.2)
  | .zero, a => a.elim
  | .sum A _, .inl a => congrArg Sum.inl (proof_toMap_ofMap A a)
  | .sum _ A', .inr a => congrArg Sum.inr (proof_toMap_ofMap A' a)

variable [∀ b, Nominal 𝔸 (base' b)]

omit [Infinite 𝔸] in
theorem proof_toMap_smul (π : FinPerm 𝔸) : (A : Ty B) → (a : TyDen (rebase f base') A) →
    toMap f base' A (π • a) = π • toMap f base' A a
  | .base _, _ => rfl
  | .unit, _ => rfl
  | .prod A A', a => Prod.ext (proof_toMap_smul π A a.1) (proof_toMap_smul π A' a.2)
  | .zero, a => a.elim
  | .sum A _, .inl a => congrArg Sum.inl (proof_toMap_smul π A a)
  | .sum _ A', .inr a => congrArg Sum.inr (proof_toMap_smul π A' a)

omit [Infinite 𝔸] in
theorem proof_ofMap_smul (π : FinPerm 𝔸) : (A : Ty B) → (a : TyDen base' (A.map f)) →
    ofMap f base' A (π • a) = π • ofMap f base' A a
  | .base _, _ => rfl
  | .unit, _ => rfl
  | .prod A A', a => Prod.ext (proof_ofMap_smul π A a.1) (proof_ofMap_smul π A' a.2)
  | .zero, a => a.elim
  | .sum A _, .inl a => congrArg Sum.inl (proof_ofMap_smul π A a)
  | .sum _ A', .inr a => congrArg Sum.inr (proof_ofMap_smul π A' a)

end TyDen

end Ref

end SSA
