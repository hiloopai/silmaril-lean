module

public import Silmaril.SSA.BasePreservation.ChangeExits.Thms

/-! # Testing replacement before composing with a caller

New S2 results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.ProducerTest
open Ref SSA.Std Escape Parameters RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}

/-- Keep just the producer data of a replacement site. -/
def code (s : Site N) : Code N s.Γ :=
  ⟨s.A, s.P, s.Q, s.c, s.ε₀, s.nb, s.exactPre, s.uniquePost⟩

/-- Compare the two producers directly, with unrestricted return and no caller frame. -/
def equation (p : Code N Γ) : Site.J N :=
  .eqReg (.arr p.A .top .one) p.c (RTm.specTm p.P p.Q) p.P

/-- A common interface at which the implementation and its continuation are separately typable.
Keep the input, forget effect promises and allow any final result. -/
def Split (t : RTm (model N) Γ l (.lab (.arr A))) (c : RTm (model N) Γ (.arr A) .reg)
    (P : Assn (model N) Γ) : Prop :=
  ∃ U : Assn (model N) (A :: Γ),
    Proven (.lab .part (exits (model N) Γ l) t (.arr A U .none)) ∧
    Proven (.reg .part (.arr A U .none) c P Fx.none)

end SSA.BasePreservation.ProducerTest
