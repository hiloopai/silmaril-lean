module

public import Silmaril.SSA.RecordSaturation.Heap.Defs
public import Silmaril.SSA.RecordSaturation.Thms
import Silmaril.Proofs.SSA.RecordSaturation.Heap

/-!
# Typed C2 at label records

New derivations for Neel Krishnaswami's original sequential heap calculus.
Only the endpoints have a syntax test. All original rules may occur in
the derivations, including nested replacement and read-only invariance.
-/

public section

namespace SSA.RecordSaturation

open Ref SSA.Std HeapTypicality BaseRuleRepair
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {A : sig.Ty} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {t u : Lbl sig Γ l k}

/-- Equality on the owned heaps alone is necessary and sufficient. -/
theorem bare_iff (ht : Straight t) (hu : Straight u)
    (dt : Der (specs N) (effects N) (.lab .part L (realize (model N) t) (M.set .none)))
    (du : Der (specs N) (effects N) (.lab .part L (realize (model N) u) (M.set .none))) :
    Der (specs N) (effects N) (.eqLab L (realize (model N) t) (realize (model N) u) M) ↔
      ∀ γ x w, w ∈ M.at γ x →
        (model N).M.out ((realize (model N) t).den γ x) w =
          (model N).M.out ((realize (model N) u).den γ x) w :=
  Proofs.bare_iff ht hu dt du

/-- At arbitrary refined exits, turn framed semantic equality into a derivation. -/
theorem heap_complete (ht : Straight t) (hu : Straight u)
    (dt : Der (specs N) (effects N) (.lab .part L (realize (model N) t) (M.set .none)))
    (du : Der (specs N) (effects N) (.lab .part L (realize (model N) u) (M.set .none)))
    (h : EqLab L (realize (model N) t) (realize (model N) u) M) :
    TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) M :=
  Proofs.heap_complete ht hu dt du h

/-- The meet rule of §4.11 for real C2 labels. No restriction on entry domains. -/
theorem heap_meet {Y : LTyR (model N) Γ k} (ht : Straight t) (hu : Straight u)
    (d : TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) M)
    (e : TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) Y) :
    TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) (M.meet Y) :=
  Proofs.heap_meet ht hu d e

/-- The existential rule of §4.11 for real C2 labels. No restriction on witnesses. -/
theorem heap_ex {B : LTyR (model N) (A :: Γ) k} (ht : Straight t) (hu : Straight u)
    (d : TypedEquation (specs N) (effects N) L.wk (realize (model N) t).wk (realize (model N) u).wk B) :
    TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) B.ex :=
  Proofs.heap_ex ht hu d

end SSA.RecordSaturation
