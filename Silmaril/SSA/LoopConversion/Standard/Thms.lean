module

public import Silmaril.SSA.LoopConversion.Standard.Defs

import Silmaril.Proofs.SSA.LoopConversion.PrivateStore

/-! An instance of the typed rule that both writes and forgets the address. -/

public section
namespace SSA.Designated.SC.Std.PrivateStore
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Total label validity from the original total derivation for the child. -/
theorem typed : CValidLabT (output (A := A)) save input :=
  Proofs.typed

/-- Each zero cell with the level-zero obligation is admitted. -/
theorem admits (l : A) : ((Heap.single l (.num 0), emp), Obs.obs 0 ∅) ∈ (input (A := A)).at () l :=
  Proofs.admits l

/-- The conversion writes one at the input location and returns unit. -/
theorem changes (l : A) :
    (model A).Mt.Exits (Labels.base save () l) (Heap.single l (.num 0)) ∅ () (Heap.single l (.num 1)) :=
  Proofs.changes l

/-- Its only model action is stable. -/
theorem priv : Labels.Private (save (A := A)) :=
  Proofs.priv

/-- The same owned heap is admitted with empty thread and lock tokens. -/
theorem empty : UniformDer.AdmitsEmpty (input (A := A)) :=
  Proofs.empty

/-- Even this part-changing label can precede silent infinite feedback. -/
theorem spin :
    CEqLab (PoolOrders.SC.EqSem.pool (thr A) equivariantD16 noInventD16 Heap.w1 localActD16)
      output (.fix .stoup (.snd .stoup)) (save.ssubst (.fix .stoup (.snd .stoup))) input :=
  Proofs.spin

end
end SSA.Designated.SC.Std.PrivateStore
