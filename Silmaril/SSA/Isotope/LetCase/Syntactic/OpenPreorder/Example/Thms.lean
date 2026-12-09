module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreorder.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreorder.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreorderExample

/-! # Regression: open preorder refinement with a free name and a binder

Over the free name `x : unit`, with the chain `a ≤ b ≤ c`:
- `forward`: `let z = a(x) in case z of inl _ => b(x) | inr _ => c(x)` refines
  `let z = c(x) in case z of inl _ => c(x) | inr _ => c(x)`. This uses `a ≤ c`,
  `b ≤ c` and `c ≤ c` under the binder;
- `forward_valid`: hence it is open ordered strong Elgot valid, and
  `forward_of_valid` recovers the refinement from validity alone;
- `backward_not` and `backward_not_valid`: the reverse is neither derivable nor
  valid. Closing at `x = ()`, the right program may leave `c` pending and
  `c ≰ a`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreorderExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement AbortSequence)
open Structural.Finite.Stop.PreorderExample (Lvl Sig)
open OpenExample (Γx nameResolved_Γx)
open scoped LetSeq.StraightLine.Structural

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
local notation "Qo" => openPreTheory (K := Unit) (P := fun _ => Lvl) (src := fun _ => U)
  (trg := fun _ => C2) (ν := String)
local notation "Ref" => Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B)
  (BoundCtx.nil : BoundCtx (Ty Empty) 0)

theorem forward : Ref lhs rhs C2 := forward_proof

theorem forward_valid : OpenElgotValid false Γx Qo dLhs dRhs :=
  (open_refinement_iff_elgot nameResolved_Γx dLhs dRhs).1 forward

theorem forward_of_valid : Ref lhs rhs C2 :=
  (open_refinement_iff_elgot nameResolved_Γx dLhs dRhs).2 forward_valid

theorem backward_not : ¬ Ref rhs lhs C2 := backward_not_proof

theorem backward_not_valid : ¬ OpenElgotValid false Γx Qo dRhs dLhs :=
  fun h => backward_not ((open_refinement_iff_elgot nameResolved_Γx dRhs dLhs).2 h)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreorderExample
