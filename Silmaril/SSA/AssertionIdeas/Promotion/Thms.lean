module

public import Silmaril.SSA.AssertionIdeas.Promotion.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Promotion.Thms

/-! # Eliminate a nonescaping cell across arbitrary back edges and strictly local calls -/

public section
namespace Silmaril.SSA.AssertionIdeas.Promotion

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Promotion
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB _root_.SSA.SepAlg

variable {L V X Y : Type} {I : Post (Heap L V) (X × V)} {Q : Post (Heap L V) Y}
  {b : Block L V X Y} {w : V} {h : Heap L V} {body : X → Block L V X Y}

theorem checked_step (ok : Checked I Q b w h) : h ∈ raw (promoted b w) (Sum.elim Q I) :=
  Proofs.SSA.AssertionIdeas.Promotion.checked_step ok

variable [DecidableEq L] [Infinite L]

/-- Equality includes safety and the same final heap, result and exit.
No disjointness from *future* allocations is assumed. -/
theorem promote (ok : ∀ x v g, g ∈ I (x, v) → Checked I Q (body x) v g) (x : X) (w : V) :
    Equation (I (x, w)) (allocated body x w) (parameterized body (x, w)) Q :=
  Proofs.SSA.AssertionIdeas.Promotion.promote ok x w

end Silmaril.SSA.AssertionIdeas.Promotion
