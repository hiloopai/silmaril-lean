module

public import Silmaril.Logic.Isabelle.HOL.Native.Thms
public import Silmaril.Logic.Lem.ToHOL.Representation.Defs
public import Silmaril.Logic.Lem.Classes.Interpretation.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Equations
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Basic.Equality

public section

/-! # When a resolved Lem comparator can use the HOL equality constant -/

namespace Silmaril.Logic.Lem.ToIsabelle.Basic

open Core
open Indreln.Binders (Ren)
open HOLLight (Eval)
open Lem.ToHOL (Covers covers_arr)

universe u

/-- Transport the complete comparison. The criterion concerns the
chosen method and imposes no decidability condition on its carrier. -/
theorem comparator_iff {S : Type} (D : HOLLight.Carrier.{u}) (e : S ≃ D.val) (cmp : S → S → Bool) :
    e.arrowCongr (e.arrowCongr Equiv.ulift.symm) cmp = HOLLight.Carrier.eq D ↔
      ∀ x y, cmp x y = true ↔ x = y :=
  Proofs.comparator_iff D e cmp

section
variable {X : Type} {sig : HOLLight.Signature} {Γ : List HOLLight.Ty}
  {N : HOLLight.Model.{u} sig} {ρ : HOLLight.TypeValuation.{u}}
  {ν : HOLLight.FreeEnv N ρ} {η : HOLLight.BoundEnv N ρ Γ} {C : HOLLight.Ty}
  (e : X ↪ (HOLLight.Value N ρ C).val) {s t : HOLLight.Tm} {v w : X}

/-- A saturated equality only needs an embedding. In particular,
it can compare represented pairs at a HOL function type. -/
theorem equal_eval (hs : Eval N ρ ν η s C (e v)) (ht : Eval N ρ ν η t C (e w))
    {cmp : X → X → Bool} (law : ∀ x y, cmp x y = true ↔ x = y) :
    Eval N ρ ν η (.equal C s t) .bool (.up (cmp v w)) :=
  HOLLight.Carrier.bool_ext (q := .up (cmp v w))
    ((HOLLight.Carrier.truth_eq _ _).trans (e.injective.eq_iff.trans (law v w).symm)) ▸ hs.equal ht

end

variable {T : TypeModel} {n : Nat} {l : Lem.ToHOL.Layout n} {δ : TyEnv n}
  {N : HOLLight.Model.{u} l.sig} {Γ : List HOLLight.Ty}
  (e : Lem.ToHOL.AtomEquiv T l δ N) (ρ : HOLLight.TypeValuation.{u})
  (ν : HOLLight.FreeEnv N ρ) (η : HOLLight.BoundEnv N ρ Γ) {a : Ty n}
  (h : Covers l.types (.arr a (.arr a .bool)))

/-- Necessary and sufficient, including for partial application and
higher-order uses. No equation for a target user constant is needed. -/
theorem eqConst_iff (cmp : Val δ a → Val δ a → Bool) :
    Eval N ρ ν η (.const (.eq (Lem.ToHOL.ty l.types a)))
      (Lem.ToHOL.ty l.types (.arr a (.arr a .bool))) (e.encode ρ _ h cmp) ↔
      ∀ x y, cmp x y = true ↔ x = y :=
  ((HOLLight.Shallow.Quote.eqConst (Lem.ToHOL.wellFormed (covers_arr.mp h).1)).eval_iff
    N ρ ν η _).trans (comparator_iff _ (e.encode ρ _ (covers_arr.mp h).1) cmp)

/-- The law belongs to the selected dictionary at this use.
The class compiler supplies the corresponding Core value. -/
theorem selected_iff {F : Fragment} {M : Model F} {d k : Nat} {γ : Ctx n d} {Δ : Ctx n k}
    {ops : Hom Data.fragment F} {rs : List (Classes.Entry F)} {r : Ren γ Δ} {b : Classes.Bindings Δ}
    {s : Term (Classes.source F) γ (.arr a (.arr a .bool))} {t : Term F Δ (.arr a (.arr a .bool))}
    (tr : Classes.Translates ops rs r b s t) (data : M.reduct ops = Data.model) (xs : Env δ Δ) :
    Eval N ρ ν η (.const (.eq (Lem.ToHOL.ty l.types a)))
      (Lem.ToHOL.ty l.types (.arr a (.arr a .bool))) (e.encode ρ _ h (t.eval M δ xs)) ↔
      ∃ cmp, Classes.Denotes M rs δ (b.values xs) s (r.pull xs) cmp ∧
        ∀ x y, cmp x y = true ↔ x = y := by
  simp only [tr.eval_iff data xs, exists_eq_left]
  exact eqConst_iff e ρ ν η h _

variable {F : Fragment} {d : Nat} {γ : Ctx n d} (M : Model F)
  (cmp : Term F γ (.arr a (.arr a .bool))) (x y : Term F γ a)

/-- Compare the occurrence compiler with a frame that allocates slots
only for the operands. Other primitives in either operand may remain
linked. Both judgments quantify over type assignments and locals. -/
theorem compare_iff (law : ∀ δ xs v w, cmp.eval M δ xs v w = true ↔ v = w) :
    (translate ((cmp.app x).app y).close).holds (expand ⟨T, M⟩) ↔
      family.holds ⟨T, M⟩ (comparison x y) := by
  rw [satisfaction, restrict_expand, comparison_iff]
  exact forall_congr' fun δ => forall_congr' fun xs => law δ xs _ _

end Silmaril.Logic.Lem.ToIsabelle.Basic
