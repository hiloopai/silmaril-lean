module

public import Silmaril.SSA.RefillCalculus.Core.Thms

import Silmaril.Proofs.SSA.RefillCalculus.Necessity

/-! Sharpness of the two refill tests in the sequential calculus
of Neel Krishnaswami. Probe with a unit exit in every frame. -/

public section

namespace SSA.RefillCalculus

open Nom SepAlg Ref Machine FreshRefill

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)

include he hi h1 h2 in
/-- Testing disposal just before a unit exit at the original part
and all frames is equivalent to room. -/
theorem room_iff_discard (P Q R : Assn I Γ)
    (hp : Silmaril.SSA.FixIgnores.Precise P) (hr : Silmaril.SSA.FixIgnores.Precise R)
    (sub : Q.Entails R) :
    P.Room (Q.wk (A := .unit)) ↔
      AgreeReg (take P (put Q (take R (RTm.exit .unit)))) (take P (RTm.exit .unit)) P :=
  Proofs.room_iff_discard he hi h1 h2 P Q R hp hr sub

include he hi h1 h2 in
/-- Testing disposal after generation just before a unit exit, with
arbitrary frames on emp, detects vector availability. -/
theorem available_iff_discard {n : ℕ} (Q R : Assn I (context I n Γ))
    (hr : Silmaril.SSA.FixIgnores.Precise R) (sub : Q.Entails R) :
    Available n (Q.wk (A := .unit)) ↔
      AgreeReg (generate n (put Q (take R (RTm.exit .unit)))) (generate n (RTm.exit .unit)) .emp :=
  Proofs.available_iff_discard he hi h1 h2 Q R hr sub

end SSA.RefillCalculus
