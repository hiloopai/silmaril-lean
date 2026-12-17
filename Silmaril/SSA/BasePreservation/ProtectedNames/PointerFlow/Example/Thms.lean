module

public import Silmaril.SSA.BasePreservation.ProtectedNames.PointerFlow.Example.Defs
public import Silmaril.SSA.BasePreservation.ObservationRelay.Thms
public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Example.Thms
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.PointerFlow.Example.Trial
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.PointerFlow.Example.Coverage

/-! # A live visible trial with unbounded inhaled names

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base S2.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.PointerFlow.Example
open Ref SSA.Std SepAlg BaseStructure Standard Escape

variable (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig)

/-- No condition on the second coordinate, even when it is the added address. -/
theorem offered (δ : (model N).env (Addr :: Γ)) (a : (model N).ty Pair) (w : Heap N) :
    w ∈ (offer N Γ).sat (δ, a) ↔ a.1 = δ.2 ∧ w = emp :=
  Proofs.offered δ a w

theorem acquires : Acquires (offer N Γ) (project (Addr :: Γ)) := Proofs.acquires

theorem checked : Checked (program N Γ) := Proofs.checked

theorem outside : ¬ Footprints.Known (offer N []) := Proofs.outside

/-- Neither policy of the observation pass succeeds, even after an earlier edit. -/
theorem outside_relay {t : RTm (model N) [] (.arr Addr) .reg}
    (e : ChangeExits.Edit (code N).c t) (cross : Bool) :
    ¬ ObservationRelay.Ready (code N) (ObservationRelay.relay cross t) :=
  Proofs.outside_relay e cross

theorem escaping : ProducerTest.Escaping (code N) := Proofs.escaping

/-- The program satisfies the visible branch of the earlier residual test. -/
theorem remaining : IsolatedCell.Remaining (code N) := Proofs.remaining

/-- The trial recovers nonblocking using a value rewrite and ghost cancellation. -/
theorem trial : Proven (ProtectedNames.trial (code N)) := Proofs.trial N

theorem comparison : Proven (ProducerTest.fresh (code N)) :=
  PointerFlow.fresh (checked N []) (fun γ _ => Visibility.Example.visible N γ) (trial N)

end SSA.BasePreservation.PointerFlow.Example
