module

import Silmaril.SSA.HandlerChains.Examples.Thms

/-! # Clients of binary meet in Neel Krishnaswami's SSA-v2

See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

namespace SSA.HandlerChains.Client
open Ref SSA.Std RecordDerivations
open RecordBasis.Example (Loc)
local notation "C" => SSA.RecordBasis.Example.cell

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {l : sig.LTy} {A : sig.Ty} {bs : List sig.Ty} {L : LTyR (model N) Γ l}
    {p q x y : Chain N Γ l A bs} {P Q : Assn (model N) (A :: Γ)} {φ ψ : Fx}

/-- Choose unrelated intermediate programs at the two input predicates. -/
theorem two_paths (h : Supported p q)
    (a : Outer StageRule (.eqLab L (label p) (label x) (.arr A P φ)))
    (b : Outer StageRule (.eqLab L (label x) (label q) (.arr A P φ)))
    (c : Outer StageRule (.eqLab L (label p) (label y) (.arr A Q ψ)))
    (d : Outer StageRule (.eqLab L (label y) (label q) (.arr A Q ψ))) :
    Der (specs N) (HeapTypicality.effects N)
      (.eqLab L (label p) (label q) (.arr A (P.or Q) (φ.both ψ))) :=
  meet h (.step (.transLab a b) trivial) (.step (.transLab c d) trivial)

/-- Use both supplied cuts. Their intermediate programs need not type on the union. -/
theorem singleton_union (φ ψ : Fx) :
    D (specs ℕ) (.eqLab Cells.Out (label Cells.left) (label Cells.right)
      ((LTyR.arr Loc (C 0) φ).meet (.arr Loc (C 1) ψ))) :=
  (two_paths Cells.supports (Cells.start (.inl rfl)) (Cells.finish (.inl rfl))
    (Cells.start (.inr rfl)) (Cells.finish (.inr rfl))).effEqLab rfl rfl

theorem third_label (i : ℕ) :
    D (specs ℕ) (.lab .part Cells.Out Cells.mixed (port Cells.both)) ∧
      ¬ D (specs ℕ) (.lab .part Cells.Out (label (Cells.middle i)) (port Cells.both)) :=
  ⟨Cells.new_cut.2.1, Cells.no_reuse i Cells.Out .part .none⟩

/-- The concrete conclusion also holds with the released sequential heap equations. -/
theorem heap_union (φ ψ : Fx) :
    Der (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab Cells.Out (label Cells.left) (label Cells.right)
        (.arr Loc ((C 0).or (C 1)) (φ.both ψ))) :=
  Cells.with_heap φ ψ

/-- Control for the rule restriction. The meet holds but extraction cannot succeed. -/
theorem discarded_tag (φ ψ : Fx) :
    let j := Judg.eqLab Cells.Out (label Limit.one) (label Limit.two)
      (.arr Loc Cells.both (φ.both ψ))
    D (specs ℕ) j ∧ ¬ Outer StageRule j :=
  ⟨(Limit.both_cases φ ψ).1, fun d => (Limit.both_cases φ ψ).2 (extract d)⟩

end SSA.HandlerChains.Client
