module

public import Silmaril.SSA.LoopConversion.Standard.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms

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

namespace SSA.LoopConversion.Labels

open Designated.Ref Designated.SC Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- On the designated standard heap, private total conversions already
have finite result sets. There is no determinacy or loop termination premise. -/
theorem standard (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
    (vu : CValidLab (.prod K J') u J') (vh : CValidLabT J' h J)
    (pt : Private t) (pu : Private u) (ph : Private h) (empty : UniformDer.AdmitsEmpty J)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  onRuns equivariantD16 noInventD16 Heap.w1 localActD16 Store.bridge.i0 ve vt vu vh pt pu ph empty
    (.inl (finite_of_steps equivariantD16 noInventD16 Heap.w1 localActD16
      (fun a w _ st => thread_choices a w st) ph vh)) sq

end SSA.LoopConversion.Labels
