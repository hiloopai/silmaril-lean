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

/-- Test just the extra location inputs fresh for the original parameters. -/
def fresh (p : Code N Γ) : Site.J N :=
  .eqReg (.arr p.A .top .one) p.c.wk (RTm.specTm p.P p.Q).wk
    ((p.P.wk (A := Addr)).and Assn.fresh)

open Nom
open scoped ProdAlg

/-- On enabled parameters each permitted fresh witness occurs in the output
value or the owned heap. This test uses just the two assertions. -/
def Escaping (p : Code N Γ) : Prop :=
  (∃ γ, (p.P.sat γ).Nonempty) ∧ ∀ (γ : (model N).env Γ), (p.P.sat γ).Nonempty →
    ∀ (y : N) (a : (model N).ty p.A) (w : Heap N), y ∉ supp γ →
      w ∈ p.Q.sat ((γ, y), a) → y ∈ supp (a, w)

/-- A common interface at which the implementation and its continuation are separately typable.
Keep the input, forget effect promises and allow any final result. -/
def Split (t : RTm (model N) Γ l (.lab (.arr A))) (c : RTm (model N) Γ (.arr A) .reg)
    (P : Assn (model N) Γ) : Prop :=
  ∃ U : Assn (model N) (A :: Γ),
    Proven (.lab .part (exits (model N) Γ l) t (.arr A U .none)) ∧
    Proven (.reg .part (.arr A U .none) c P Fx.none)

end SSA.BasePreservation.ProducerTest
