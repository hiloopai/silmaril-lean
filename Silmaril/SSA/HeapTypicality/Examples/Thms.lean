module

public import Silmaril.SSA.HeapTypicality.Examples.Defs
public import Silmaril.SSA.HeapTypicality.Blocks.Thms
import Silmaril.Proofs.SSA.HeapTypicality.Allocate
import Silmaril.Proofs.SSA.HeapTypicality.PutBack

/-! # Positive and negative examples of heap normalization -/

public section

namespace SSA.HeapTypicality.Examples

open Nom Ref SSA.Std Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- No old value needs to be named in the input context. -/
theorem putBack_eq (l : Tm sig .pure Γ (.base .loc)) (φ : Fx) :
    Der (specs N) (effects N) (.eqReg (.arr .unit (ptAny l).wk φ)
      (realize (model N) (putBack l)) (RTm.exit .unit) (ptAny l)) :=
  Proofs.putBack_eq l φ

/-- All members of the allocation family are totally correct. -/
theorem alloc_total (k : ℕ) (P : Assn (model N) Γ) :
    Der (specs N) (effects N) (.reg .tot (.arr .unit .top .one)
      (realize (model N) (allocate k)) P Fx.detNb) :=
  Proofs.alloc_total k P

theorem alloc_run (k : ℕ) (γ : (model N).env Γ) (w : Heap N) :
    ∃ B u, (model N).M.Exits ((realize (model N) (allocate k)).den γ) w B PUnit.unit u ∧
      B.card = k ∧ Disjoint B (supp γ) ∧ B ⊆ u.dom ∧ w.dom ⊆ u.dom :=
  Proofs.alloc_run k γ w

/-- With empty input and a unit result, two retained cells already
preclude every functional specification with just one fresh parameter. -/
theorem alloc_iff (k : ℕ) :
    (∃ Q : Assn (model N) [.unit, .base .loc], NoChoice Q ∧ Der (specs N) (effects N)
      (.eqReg (.arr .unit .top .one) (realize (model N) (allocate k)) (RTm.specTm .emp Q) .emp)) ↔
      k ≤ 1 :=
  Proofs.alloc_iff k

end SSA.HeapTypicality.Examples
