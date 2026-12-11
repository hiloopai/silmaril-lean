module

public import Silmaril.Logic.Lem.Numeric.Adapter.Match
public import Silmaril.Logic.Lem.Numeric.Shallow.Defs
public import Silmaril.Logic.Lem.Resolution.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Proofs
open Core (TypeModel TyEnv Fragment Model NumExpr)
variable {n k m l : Nat} {T : TypeModel} {F : Fragment}

theorem pull_at {s : Scheme m l} {cs : List (Constraint k)}
    {obs : Adapter.Observations m l n k} (u : Adapter.Match s cs obs)
    (v : s.Values T) (ν : Assignment k) (ok : Satisfies cs ν) (δ : TyEnv n) :
    letI := T
    HEq (Scheme.Values.pull v u.types u.sizes u.admitted ν ok δ)
      (v _ (u.admitted ν ok) (fun j => ((u.types j).erase ν).denote δ)) := by
  let _ := T
  have env : (fun j => ((u.types j).erase ν).denote δ) = (fun j => (u.types j).denote ν δ) :=
    funext fun j => (u.types j).denote_erase ν δ
  rw [env]
  exact cast_heq _ _

theorem pull (f : Family F) (M : @Model (Vector.types T) F)
    {cs : List (Constraint l)} (τ : Fin f.arity → Ty m l) (σ : Fin f.lengths → NumExpr l)
    (valid : ∀ ν, Satisfies cs ν → Satisfies f.scheme.ranges (fun j => (σ j).eval ν)) :
    (Scheme.mk cs (f.scheme.body.subst τ σ)).denote M (f.global τ σ valid).expr =
      Scheme.Values.pull (f.denote M) τ σ valid := by
  let _ := Vector.types T
  funext ν ok δ
  have e := f.eval_global (M := M) (Γ := fun _ => Fin.elim0) τ σ valid ν ok δ (fun i => i.elim0)
  have env : (fun i => ((τ i).erase ν).denote δ) = (fun i => (τ i).denote ν δ) :=
    funext fun i => (τ i).denote_erase ν δ
  rw [env] at e
  exact eq_of_heq ((cast_heq _ _).trans (e.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))

open Elaboration Shallow
variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
  {b : Build t reg w fs} {path : Key} {p : FamilyProfile}

theorem lookup :
    (family? b path p).isSome ↔ ∃ k f, (publicNames b.exports).Resolves path k ∧
      b.world.familyAt k = some f ∧ f.profile = p := by
  constructor
  · intro h
    let v := (family? b path p).get h
    exact ⟨v.key, v.family, v.resolves, v.found, rfl⟩
  · rintro ⟨k, f, resolved, found, rfl⟩
    simp only [family?, resolved.resolve, Except.toOption, bind, Option.bind]
    split <;> simp_all

end Silmaril.Logic.Lem.Numeric.Proofs
