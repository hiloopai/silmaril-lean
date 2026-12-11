module

public import Silmaril.Logic.HOL4.Notation
public import Silmaril.Logic.HOL4.FromLem.Thms
public import Silmaril.Logic.Lem.Classes.Interpretation.Thms

@[expose] public section

/-! # Polymorphic comparisons at the HOL4 kernel equality -/

namespace Silmaril.Logic.HOL4.FromLem.Basic

open Lem
variable {O : TypeOps} {S : Signature O} {n : Nat} {Γ : List (Ty O n)}

def cmpTy (A : Ty O n) : Ty O n := .arr A (.arr A .bool)

/-- Eta expansion permits higher-order uses of the distinguished equality. -/
def eqT (A : Ty O n) : Term S Γ (cmpTy A) := hol4%[fun x y => x = y]

/-- Represent the negation emitted for the HOL inequality example. -/
def neT (A : Ty O n) : Term S Γ (cmpTy A) := hol4%[fun x y => (x = y) = [.bool false]]

variable {Δ : List (Ty O 0)} (N : Model S) (A : Ty O 0) (η : Env N.families Δ)

theorem eqT_true (x y : Value N.families A) :
    (eqT A).denote N η x y = true ↔ x = y := by
  classical exact decide_eq_true_iff

theorem neT_true (x y : Value N.families A) :
    (neT A).denote N η x y = true ↔ x ≠ y := by
  classical
  exact decide_eq_true_iff.trans (Bool.eq_false_iff.trans (eqT_true N A η x y).not)

theorem neT_not (x y : Value N.families A) :
    (neT A).denote N η x y = !((eqT A).denote N η x y) := by
  apply Bool.eq_iff_iff.mpr
  erw [neT_true, Bool.not_eq_true', Bool.eq_false_iff]
  exact (eqT_true N A η x y).not.symm

private theorem comparator_heq (P : Prop → Prop) {X Y : Type} (e : X = Y) (f : X → X → Bool) (g : Y → Y → Bool)
    (h : ∀ x y, f x y = true ↔ P (x = y)) : HEq f g ↔ ∀ x y, g x y = true ↔ P (x = y) := by
  subst Y
  exact ⟨fun k => eq_of_heq k ▸ h, fun k => heq_of_eq (funext fun x => funext fun y =>
    Bool.eq_iff_iff.mpr ((h x y).trans (k x y).symm))⟩

/-- Given the operand carrier, the equality law alone characterizes the curried value. -/
theorem eqT_heq_iff {X : Type} (e : Value N.families A = X) (g : X → X → Bool) :
    HEq ((eqT A).denote N η) g ↔ ∀ x y, g x y = true ↔ x = y :=
  comparator_heq id e _ g (eqT_true N A η)

theorem neT_heq_iff {X : Type} (e : Value N.families A = X) (g : X → X → Bool) :
    HEq ((neT A).denote N η) g ↔ ∀ x y, g x y = true ↔ x ≠ y :=
  comparator_heq Not e _ g (neT_true N A η)

variable {T : Core.TypeModel} {B : Library O} (K : KernelModel O) (std : Standard B K.families)
  (σ : Fin n → Ty O 0) (a : Core.Ty n)
  (ν : @HOL.FreeEnv _ K.families.toHOL) (ρ : Env K.families Δ)

include std in
/-- Necessary and sufficient for replacing the entire function, including at arrow types. -/
theorem kernel_iff (f : Core.Val (params K.families σ) a → Core.Val (params K.families σ) a → Bool) :
    letI := K.families.toHOL
    letI := K.terms
    HEq ((eqT (S := S) ((ty B a).subst σ)).lower.typing.value ν ρ) f ↔
      ∀ x y, f x y = true ↔ x = y := by
  rw [Term.value_lower]
  exact eqT_heq_iff (K.restrict S) _ ρ (value_ty std σ a) f

include std in
/-- Class dispatch selects the comparator. Its signature alone grants no equality law. -/
theorem selected_iff {F : Core.Fragment} {M : Core.Model F} {d k : Nat}
    {γ : Core.Ctx n d} {δ : Core.Ctx n k} {ops : Core.Hom Core.Data.fragment F}
    {rs : List (Classes.Entry F)} {r : Indreln.Binders.Ren γ δ} {b : Classes.Bindings δ}
    {s : Core.Term (Classes.source F) γ (.arr a (.arr a .bool))}
    {t : Core.Term F δ (.arr a (.arr a .bool))}
    (tr : Classes.Translates ops rs r b s t) (data : M.reduct ops = Core.Data.model)
    (xs : Core.Env (params K.families σ) δ) :
    letI := K.families.toHOL
    letI := K.terms
    HEq ((eqT (S := S) ((ty B a).subst σ)).lower.typing.value ν ρ) (t.eval M _ xs) ↔
      ∃ f, Classes.Denotes M rs _ (b.values xs) s (r.pull xs) f ∧
        ∀ x y, f x y = true ↔ x = y := by
  simp only [tr.eval_iff data xs, exists_eq_left]
  exact kernel_iff K std σ a ν ρ _

end Silmaril.Logic.HOL4.FromLem.Basic
