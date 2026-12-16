module

public import Silmaril.SSA.FootprintCompleteness.Dispatch.Defs
import Silmaril.Proofs.SSA.FootprintCompleteness.Dispatch

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness

variable {l : sig.LTy} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {r s : RTm (model N) Γ (.arr l.erase) .reg} {d n e m : ℕ}

/-- Routing a block produces an actual real loop-free region in C2. -/
theorem route_real (h : Block l.erase d n r) :
    ∃ t : Reg sig Γ l, heapStraight t ∧ realize (model N) t = route l r :=
  Proofs.route_real h

/-- The tagged return and the multi-exit tree are identical, also for
effectful or recursive prefixes. Erasure retains each tag and payload. -/
theorem route_den (r : RTm (model N) Γ (.arr l.erase) .reg) (γ : (model N).env Γ) :
    (route l r).den γ = r.den γ :=
  Proofs.route_den r γ

/-- Derive the dispatcher typing using only the original structural
rules, for any action and equation table. -/
theorem typed_dispatcher {Sg : Specs (model N)} (L : LTyR (model N) Γ l) :
    Der Sg (effects N) (.lab .part L (realize (model N) (dispatcher l)) (.arr l.erase (packed L) .none)) :=
  Proofs.typed_dispatcher L

/-- Stoup-let congruence lifts a tagged equation into a literal
multi-exit derivation without extending the rule table. -/
theorem route_der {Sg : Specs (model N)} {φ : Fx}
    (h : Der Sg (effects N) (.eqReg (.arr l.erase (packed L) φ) r s P)) :
    Der Sg (effects N) (.eqReg L (route l r) (route l s) P) :=
  Proofs.route_der h

/-- Semantic equivalence in both directions, without a block hypothesis. -/
theorem route_eq_iff (L : LTyR (model N) Γ l) (r s : RTm (model N) Γ (.arr l.erase) .reg)
    (P : Assn (model N) Γ) (φ : Fx) :
    EqReg L (route l r) (route l s) P ↔ EqReg (.arr l.erase (packed L) φ) r s P :=
  Proofs.route_eq_iff L r s P φ

end SSA.FootprintCompleteness
