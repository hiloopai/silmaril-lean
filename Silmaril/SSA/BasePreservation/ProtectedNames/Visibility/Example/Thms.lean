module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Example.Defs
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Visibility.Example.Live

/-! # Using a strictly partial representative

Independent proofs for **Neel Krishnaswami**'s *ssa-v2* base system.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.Visibility.Example
open Ref SSA.Std BaseStructure.Standard Escape

variable (N : Type) [DecidableEq N] [Infinite N]

/-- Every fresh witness is returned and the exit heap is empty. -/
theorem visible (γ : (model N).env []) : ¬ IsolatedCell.Hidden (returnedName N []) γ :=
  Proofs.visible N γ

/-- The identity binding can be erased. The scratch acquisition and release then cancel. -/
theorem scratch :
    Proven (.reg .part (restricted N) (separated N) .emp Fx.none) ∧
      Proven (.eqReg (restricted N) (separated N) (.new (temporary N [Addr])) .emp) :=
  Proofs.scratch N

/-- At an inhabited input, no exit or grade gives this representative a total typing. -/
theorem no_total {L : LTyR (model N) [Addr] (.arr Addr)} {ε : Fx} {P : Assn (model N) [Addr]}
    (h : ∃ γ w, w ∈ P.sat γ) : ¬ Proven (.reg .tot L (separated N) P ε) :=
  Proofs.no_total N h

/-- Use promotion on the original inhale and the strictly partial representative. -/
theorem comparison : Proven (ProducerTest.fresh (Generation.Test.code N)) :=
  Proofs.comparison N

end SSA.BasePreservation.Visibility.Example
