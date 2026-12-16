module

public import Silmaril.SSA.ResumptionModel.Fixed.Thms

/-! # A per-position bound on Neel Krishnaswami's segment monad -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L X : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X] (K : Type*) (E : Seg.NEnv 𝔸 P L)

/-- Waiting, which is built into the unit, must fit the bound. -/
def WaitBound : Prop := ∀ p : P, Bounded K (Seg.waitN.{u,u} E p).ex

def Within (a : (Seg.segN 𝔸 E).T X) : Prop := ∀ p, Bounded K (a.1.1 p).ex

end Silmaril.SSA.ResumptionModel
