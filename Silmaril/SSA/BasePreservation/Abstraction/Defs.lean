module

public import Silmaril.SSA.BasePreservation.AddressTest.Thms
public import Silmaril.SSA.BasePreservation.RootBeta.Thms
public import Silmaril.SSA.BasePreservation.Grades.Thms

/-! # Does abstraction reflect equations in the base calculus?

New S2 tests for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.Abstraction
open Ref SSA.Std Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- Ignore the new argument by binding a label outside the lambda. -/
def delay (A : sig.Ty) (r : RTm (model N) Γ l .reg) : RTm (model N) Γ l (.lab (.arr A)) :=
  .slet (.lam (A := .unit) r.wk) (.lam (.app .stoup .unit))

/-- The converse to lambda congruence, only for a discarded address.
Both body typings are available in the larger context. -/
def ReflectsConstants (N : Type) [DecidableEq N] [Infinite N] : Prop :=
  ∀ {Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg},
    Proven (.reg .part (L.wk (A := Addr)) r.wk P.wk Fx.none) →
    Proven (.reg .part (L.wk (A := Addr)) t.wk P.wk Fx.none) →
    Proven (.eqLab L (.lam r.wk) (.lam t.wk) (.arr Addr P.wk .none)) →
    Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk P.wk)

end SSA.BasePreservation.Abstraction
