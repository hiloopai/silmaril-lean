module

public import Silmaril.SSA.RecordSaturation.Defs

/-! Substitution on the embedded real terms used by dispatch and by C2. -/

public section

namespace SSA.RecordSaturation.Proofs

open Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {p : sig.CTy}

theorem rename (v : LTm sig Γ l p) (ρ : Ren Γ Δ) :
    realize (model N) (v.ren ρ) = (realize (model N) v).ren ρ := by
  induction v generalizing Δ <;> simp only [realize, RTm.ren, LTm.ren, *]

private theorem realize_wk {A : sig.Ty} (v : LTm sig Γ l p) :
    (realize (model N) v).wk (A := A) = realize (model N) v.wk :=
  (rename v Ren.wk).symm

theorem plug {k : sig.LTy} (v : LTm sig Γ l p) (s : Lbl sig Γ k l) :
    (realize (model N) v).ssubst (realize (model N) s) = realize (model N) (v.ssubst s) := by
  induction v <;> simp only [realize, RTm.ssubst, LTm.ssubst, realize_wk, *]

end SSA.RecordSaturation.Proofs
