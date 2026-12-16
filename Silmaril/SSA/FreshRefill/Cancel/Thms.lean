module

public import Silmaril.SSA.FreshRefill.Total.Thms

import Silmaril.Proofs.SSA.FreshRefill.Cancel

/-! Cancellation of temporary storage after generating several names.
Neel Krishnaswami's sequential calculus, theory §5.3. -/

public section

namespace SSA.FreshRefill

open Nom SepAlg Machine Ref Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {A : S.Ty} {n : ℕ}
  (P : Assn I (A :: context I n Γ))

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)

include he hi h1 h2 in
/-- Fresh introduction followed by removal restores the whole state.
Precision is required per witness, not uniqueness of the witness. -/
theorem restores (ha : Available n P) (hp : Precise P) (γ : I.env Γ) (w : W) :
    I.M.OutIs ((generate n (.inhale A P (.exhale .unit P.wk (RTm.exit .unit)))).den γ)
      w {Res.mk ∅ (PUnit.unit, w)} :=
  Proofs.restores P he hi h1 h2 ha hp γ w

include he hi h1 h2 in
/-- Vector new-inhale-exhale with an arbitrary continuation that cannot
refer to the temporary names or the discarded witness. -/
theorem cancel (ha : Available n P) (hp : Precise P) (r : RTm I Γ k .reg) (F : Assn I Γ) :
    AgreeReg (generate n (.inhale A P (.exhale .unit P.wk (liftTail n r).wk.wk))) r F :=
  Proofs.cancel P he hi h1 h2 ha hp r F

end SSA.FreshRefill
