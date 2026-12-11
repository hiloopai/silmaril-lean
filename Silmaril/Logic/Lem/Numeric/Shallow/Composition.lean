module

public import Silmaril.Logic.Lem.Numeric.Shallow.Thms

/-! # Composing admitted specializations of complete families -/

public section
namespace Silmaril.Logic.Lem.Numeric
open Core (NumExpr TypeModel TyEnv Model Fragment)
variable {n k m l p r : Nat} {T : TypeModel} {s : Scheme n k}
  {cs : List (Constraint l)} {ds : List (Constraint r)}
  (τ : Fin n → Ty m l) (σ : Fin k → NumExpr l) (υ : Fin m → Ty p r) (η : Fin l → NumExpr r)

private theorem sizes_id (e : NumExpr k) : e.subst .var = e := by
  induction e <;> simp only [NumExpr.subst, *]

theorem Ty.subst_id (a : Ty n k) : a.subst .param .var = a := by
  induction a <;> simp only [Ty.subst, sizes_id, *]

private theorem sizes_comp (e : NumExpr k) :
    (e.subst σ).subst η = e.subst (fun j => (σ j).subst η) := by
  induction e <;> simp only [NumExpr.subst, *]

theorem Ty.subst_comp (a : Ty n k) :
    (a.subst τ σ).subst υ η = a.subst (fun j => (τ j).subst υ η) (fun j => (σ j).subst η) := by
  induction a <;> simp only [Ty.subst, sizes_comp, *]

/-- Precomposition transports arbitrary established arithmetic facts,
including strict position bounds represented by a successor inequality. -/
theorem Entails.subst {cs : List (Constraint k)} {ds : List (Constraint l)} {c : Constraint k}
    (fact : Entails cs c) (valid : ∀ ν, Satisfies ds ν → Satisfies cs (fun j => (σ j).eval ν)) :
    Entails ds (c.subst σ) :=
  fun ν ok => (c.holds_subst σ ν).mpr (fact _ (valid ν ok))

variable (valid : ∀ ν, Satisfies cs ν → Satisfies s.ranges (fun j => (σ j).eval ν))
  (next : ∀ ν, Satisfies ds ν → Satisfies cs (fun j => (η j).eval ν))

include valid next in
/-- The composed call does not have to repeat proof search. -/
theorem admitted_comp (ν : Assignment r) (ok : Satisfies ds ν) :
    Satisfies s.ranges (fun j => ((σ j).subst η).eval ν) := by
  simp only [NumExpr.eval_subst]
  exact valid _ (next ν ok)

private theorem at_eq (v : s.Values T) {ν μ} {a b} {δ ε} (sizes : ν = μ) (types : δ = ε) :
    HEq (v ν a δ) (v μ b ε) := by cases sizes; cases types; rfl

private theorem across {a b : Ty p r} (eq : a = b) {v : (Scheme.mk ds a).Values T}
    {u : (Scheme.mk ds b).Values T} (atSize : ∀ ν ok δ, HEq (v ν ok δ) (u ν ok δ)) : HEq v u := by
  cases eq
  apply heq_of_eq
  funext ν ok δ; exact eq_of_heq (atSize ν ok δ)

theorem Scheme.Values.pull_id (v : s.Values T) :
    HEq (Scheme.Values.pull v (cs := s.ranges) .param .var (fun _ h => h)) v := by
  exact across s.body.subst_id fun _ _ _ => cast_heq _ _

/-- Specialize in two stages or simultaneously. The only difference
in the dependent function types is the presentation of the substituted body. -/
theorem Scheme.Values.pull_comp (v : s.Values T) :
    HEq (Scheme.Values.pull (Scheme.Values.pull v τ σ valid) υ η next)
      (Scheme.Values.pull v (fun j => (τ j).subst υ η) (fun j => (σ j).subst η)
        (admitted_comp σ η valid next)) := by
  let _ := T
  exact across (Ty.subst_comp τ σ υ η s.body) fun ν _ δ => (cast_heq _ _).trans ((cast_heq _ _).trans ((at_eq v
    (funext fun j => ((σ j).eval_subst η ν).symm) (funext fun j => ((τ j).denote_subst υ η ν δ).symm)).trans
    (cast_heq _ _).symm))

variable {F G : Fragment} {M : @Model (Vector.types T) F} {N : @Model (Vector.types T) G}

/-- Calling a realized wrapper in the extended world and calling the
original family at the composed arguments denote the same function.
Batch installation supplies the realization. -/
theorem Adapter.Realization.denote_comp (f : Family F)
    (τ : Fin f.arity → Ty m l) (σ : Fin f.lengths → NumExpr l)
    (valid : ∀ ν, Satisfies cs ν → Satisfies f.scheme.ranges (fun j => (σ j).eval ν))
    (i : Adapter.Realization M ⟨cs, f.scheme.body.subst τ σ⟩ (f.global τ σ valid).expr N) :
    let staged := i.family.global υ η next
    let direct := f.global (fun j => (τ j).subst υ η) (fun j => (σ j).subst η) (admitted_comp σ η valid next)
    HEq ((Scheme.mk ds staged.type).denote N staged.expr) ((Scheme.mk ds direct.type).denote M direct.expr) := by
  dsimp only
  erw [i.family.denote_pull υ η next, f.denote_pull, i.denote, f.denote_pull]
  exact Scheme.Values.pull_comp τ σ υ η valid next _

/-- Reuse an already compiled family of specializations, or compile
the composed call. Transport accounts only for substitution associativity. -/
theorem Family.compile_comp (f : Family F)
    (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (τ : Fin f.arity → Ty m l) (σ : Fin f.lengths → NumExpr l)
    (valid : ∀ ν, Satisfies cs ν → Satisfies f.scheme.ranges (fun j => (σ j).eval ν)) :
    letI := Vector.types T
    let first := f.global τ σ valid
    let a := Scheme.mk cs first.type
    let direct := f.global (fun j => (τ j).subst υ η) (fun j => (σ j).subst η) (admitted_comp σ η valid next)
    let b := Scheme.mk ds direct.type
    HEq (Scheme.Values.pull (a.valuesEquiv _ ((a.definitions D.hom V.hom first.expr).model M)) υ η next)
      (b.valuesEquiv _ ((b.definitions D.hom V.hom direct.expr).model M)) := by
  dsimp only
  erw [Scheme.denote_compile D V, Scheme.denote_compile D V, f.denote_pull, f.denote_pull]
  exact Scheme.Values.pull_comp τ σ υ η valid next _

end Silmaril.Logic.Lem.Numeric
