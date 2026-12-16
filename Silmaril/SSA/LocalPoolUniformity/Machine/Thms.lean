module

public import Silmaril.SSA.LocalPoolUniformity.Machine.Defs
import Silmaril.Proofs.SSA.LocalPoolUniformity.Locality
import Silmaril.SSA.Krishnaswami.Par.GhostAlongTwo.Thms

/-! Machine hypotheses of the original pool comparison and typed label rules. -/

public section

namespace SSA.LocalPoolUniformity

open Nom SepAlg Pool.PoolTraces.Uniformity
open scoped ProdAlg

theorem w1 : NomSepAlg.W1 ℤ World := Proofs.w1

theorem equivariant : model.mach.Equivariant := Proofs.equivariant

theorem noInvent : model.mach.NoInvent := Proofs.noInvent

/-- All base actions satisfy I9, including frame extension for a fresh outcome. -/
theorem localActions (a : realSig.Act) : model.mach.LocalAct a := Proofs.localActions a

/-- The real machine has locality even as a machine on the extended signature. -/
theorem realLocal (a : sig.Act) : (engine .real).LocalAct a := by
  refine Machine.only_localAct ?_ a
  rintro ⟨_, x⟩ ⟨f, rfl⟩
  exact Machine.localAct_base (localActions ⟨f, x⟩)

/-- On the original typed thread machine, every lifted base action is local. -/
theorem typedRealLocal (a : realSig.Act) : model.Mt.LocalAct (liftOp a) :=
  Machine.only_localAct_of (show Machine.TStep ℤ realSig (Ref.TyDen base) World (liftOp a) from trivial)
    (Machine.localAct_base (localActions a))

theorem engineEquivariant (m : Mode) : (engine m).Equivariant := by
  cases m
  · exact Machine.only_equivariant (Machine.withGhost_equivariant equivariant) (fun _ _ h => h)
  · exact Ref.Model.mt_equivariant equivariant

theorem engineNoInvent (m : Mode) : (engine m).NoInvent := by
  cases m
  · exact Machine.only_noInvent (Machine.withGhost_noInvent noInvent w1)
  · exact Ref.Model.mt_noInvent noInvent w1

theorem enginePers (m : Mode) (a : sig.Act) : (engine m).PersAct a := by
  cases m
  · exact (realLocal a).persAct
  · exact Ref.Model.mt_persAct (I := model) localActions w1 a

theorem realStep (m : Mode) (a : realSig.Act) (w : World) :
    (engine m).step (liftOp a) w = machine.step a w := by
  cases m
  · exact Machine.only_step_of (show realOp (liftOp a) from ⟨_, rfl⟩) w
  · exact Machine.only_step_of (show Machine.TStep ℤ realSig (Ref.TyDen base) World (liftOp a) from trivial) w

end SSA.LocalPoolUniformity
