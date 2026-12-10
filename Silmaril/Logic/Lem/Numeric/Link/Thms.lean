module

public import Silmaril.Logic.Lem.Numeric.Link.Defs
public import Silmaril.Logic.Lem.Numeric.Expression.Thms

/-! # Observation of specialized declarations and identity of linked instances -/

public section
namespace Silmaril.Logic.Lem.Numeric.Scheme

open Core (Fragment Hom NumExpr Ref TypeModel Model TyEnv)

variable {F : Fragment} {k l n m : Nat}

theorem body?_scheme (s : Scheme n k) (D : Hom Core.Data.fragment F) (V : Hom Vector.fragment F)
    (body : s.Body F) (ν : Assignment k) :
    (s.body? D V body ν).map Sigma.fst = s.specialize? ν := by
  by_cases h : Satisfies s.ranges ν <;> simp [body?, specialize?, h]

theorem use?_spec (s : Scheme m l) (f : Hom s.fragment F) (cs : List (Constraint k))
    (τ : Fin m → Ty n k) (σ : Fin l → NumExpr k) {g : Global F n cs}
    (h : s.use? f cs τ σ = some g) (ν : Assignment k) (ok : Satisfies cs ν) :
    let μ := fun i => (σ i).eval ν
    g.type = s.body.subst τ σ ∧ ∃ valid : Satisfies s.ranges μ,
      (g.atSize ν ok).val = ⟨_, f _ (.mk μ valid), fun i => (τ i).erase ν⟩ := by
  unfold use? at h
  split at h <;> cases h
  exact ⟨rfl, Solver.instance_sound s σ ‹_› ν ok, rfl⟩

/-- In the conservative extension each admitted symbol denotes the original
numeric body at its own assignment, for every ordinary type interpretation. -/
theorem eval_instance {T : TypeModel} {M : @Model (Vector.types T) F}
    (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (s : Scheme n k) (body : s.Body F) (ν : Assignment k) (ok : Satisfies s.ranges ν)
    (δ : TyEnv n) :
    letI := Vector.types T
    (s.definitions D.hom V.hom body).extend M _ (.inr (.mk ν ok)) δ =
      body.eval M ν ok δ (fun i => i.elim0) :=
  body.eval_lower D V ν ok δ (fun i => i.elim0)

end Silmaril.Logic.Lem.Numeric.Scheme

namespace Silmaril.Logic.Lem.Numeric

variable {T : Core.TypeModel} {F : Core.Fragment} {M : @Core.Model (Vector.types T) F}
  {n k d : Nat} {cs : List (Constraint k)} {Γ : Context n k d}

private theorem eval_ref [Core.TypeModel] {G : Core.Ctx n d}
    (N : Core.Model F) (δ : Core.TyEnv n) (ρ : Core.Env δ G)
    (r : Core.Ref F n) {a} (e : r.type = a) :
    HEq ((r.term e).eval N δ ρ) (N _ r.sym (fun i => (r.args i).denote δ)) := by
  cases e
  exact cast_heq _ _

/-- The casts in a Core reference only align the instantiated carriers. -/
theorem Global.eval_expr (g : Global F n cs) (ν : Assignment k) (ok : Satisfies cs ν)
    (δ : Core.TyEnv n) (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    let r := (g.atSize ν ok).val
    HEq (g.expr.eval M ν ok δ ρ) (M _ r.sym (fun i => (r.args i).denote δ)) := by
  letI := Vector.types T
  exact eval_ref M δ ρ _ _

/-- Specialization invokes the original symbol at the computed size assignment
and the callee's type environment. No solver or symbol search is assumed. -/
theorem Family.eval_global (p : Family F) (τ : Fin p.arity → Ty n k) (σ : Fin p.lengths → Core.NumExpr k)
    (valid : ∀ ν, Satisfies cs ν → Satisfies p.scheme.ranges (fun i => (σ i).eval ν))
    (ν : Assignment k) (ok : Satisfies cs ν) (δ : Core.TyEnv n)
    (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    HEq ((p.global τ σ valid).expr.eval M ν ok δ ρ)
      (M _ (p.symbol _ (valid ν ok)) (fun i => ((τ i).erase ν).denote δ)) :=
  Global.eval_expr _ ν ok δ ρ

end Silmaril.Logic.Lem.Numeric
