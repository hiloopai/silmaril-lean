module

public import Silmaril.SSA.TypedCompleteness.Permissive.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Permissive.Reduction

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Permissive

open Ref SSA.Std HeapTypicality
open Silmaril.SSA.AssertionCompleteness (realize heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {P : Assn (model N) Γ} {ε δ : Fx}

/-- Transport an arbitrary original equation to any refined exits admitting both terms.
No loop-freedom or unrefined equation is needed. -/
theorem change_exits {L K : LTyR (model N) Γ l} {r s : Reg sig Γ l}
    (hr : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε))
    (hs : Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ))
    (eq : Der (specs N) (effects N) (.eqReg K (realize (model N) r) (realize (model N) s) P)) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) :=
  Proofs.change_exits hr hs eq

/-- Typed C2 reduces exactly to one exit with the universal assertion and identity effect. -/
theorem typedC2_iff_freePost : TypedC2 N ↔ FreePost N :=
  Proofs.typedC2_iff_freePost

/-- The residual problem can be tested on bare heaps at a completely permissive exit. -/
theorem failure_iff : ¬ TypedC2 N ↔
    ∃ (Γ : Ctx sig) (A : sig.Ty) (P : Assn (model N) Γ) (r s : Reg sig Γ (.arr A)),
      heapStraight r ∧ heapStraight s ∧ ¬ Existing.existing r ∧
      Der (specs N) (effects N) (.reg .part (.arr A .top .one) (realize (model N) r) P Fx.none) ∧
      Der (specs N) (effects N) (.reg .part (.arr A .top .one) (realize (model N) s) P Fx.none) ∧
      (∀ γ w, w ∈ P.sat γ →
        (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w) ∧
      ¬ Der (specs N) (effects N) (.eqReg (.arr A .top .one) (realize (model N) r) (realize (model N) s) P) :=
  Proofs.failure_iff

open FootprintCompleteness

/-- Compare only the bounded subheaps. No upward closure of the exit assertion is required. -/
theorem based {U : Assn (model N) (A :: Γ)} {r s : Reg sig Γ (.arr A)} {φ : Fx} {d n e m k : ℕ}
    (hr : Block A d n (realize (model N) r)) (hs : Block A e m (realize (model N) s))
    (hp : Based k P) (hb : OneLive n (realize (model N) r) (small k P))
    (tr : Der (specs N) (effects N) (.reg .part (.arr A U φ) (realize (model N) r) P ε))
    (ts : Der (specs N) (effects N) (.reg .part (.arr A U φ) (realize (model N) s) P δ))
    (h : ∀ γ w, w ∈ (small k P).sat γ →
      (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) (realize (model N) r) (realize (model N) s) P) :=
  Proofs.based hr hs hp hb tr ts h

end SSA.TypedCompleteness.Permissive
