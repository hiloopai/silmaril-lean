module

public import Silmaril.SSA.TypedCompleteness.Exchange.Defs
public import Silmaril.SSA.VectorTypicality.Examples.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Example

/-!
# Exchange in Neel Krishnaswami's original SSA heap rules

New proofs over *ssa-v2*, notes/lab-assertions.md §§4.10, 6.4.
See NOTICES/KrishnaswamiSSA.
-/

public section

namespace SSA.TypedCompleteness.Exchange

open Ref SSA.Std HeapTypicality Chains
open Silmaril.SSA.AssertionCompleteness (realize)
open VectorTypicality (cells two)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
  (v z : Tm sig .pure Γ (.base .val)) {t : Reg sig (.base .loc :: .base .loc :: Γ) (.arr A)}
  {L : LTyR (model N) Γ (.arr A)} {P : Assn (model N) Γ} {ε δ : Fx}

/-- On any input, exchange two retained allocations at the universal post. -/
theorem permissive (ht : Chain (realize (model N) t)) :
    Der (specs N) (effects N) (.eqReg (.arr A .top .one)
      (realize (model N) (first v z t)) (realize (model N) (second v z t)) P) :=
  Proofs.permissive v z ht

/-- At arbitrary exits it suffices to type each order. The continuation
can allocate arbitrarily many more cells and use both addresses. -/
theorem swap (ht : Chain (realize (model N) t))
    (hr : Der (specs N) (effects N) (.reg .part L (realize (model N) (first v z t)) P ε))
    (hs : Der (specs N) (effects N) (.reg .part L (realize (model N) (second v z t)) P δ)) :
    Der (specs N) (effects N) (.eqReg L
      (realize (model N) (first v z t)) (realize (model N) (second v z t)) P) :=
  Proofs.swap v z ht hr hs

/-- The adaptive exclusion tests in both orders are necessary as well as sufficient. -/
theorem swap_iff (ht : Chain (realize (model N) t)) :
    Der (specs N) (effects N) (.eqReg L
      (realize (model N) (first v z t)) (realize (model N) (second v z t)) P) ↔
    Uniform L (realize (model N) (first v z t)) P ∧
    Uniform L (realize (model N) (second v z t)) P :=
  Proofs.swap_iff v z ht

/-- Recover the vector exchange example in the original calculus, at the
post describing both cells and the address of the logical first cell. -/
theorem two_cells (m n : ℕ) (φ : Fx) :
    Der (specs N) (effects N) (.eqReg (.arr (.base SBase.loc : sig.Ty) ((cells m n).hidden 2) φ)
      (realize (model N) (two m n false)) (realize (model N) (two n m true)) .emp) :=
  Proofs.two_cells m n φ

end SSA.TypedCompleteness.Exchange
