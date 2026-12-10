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
