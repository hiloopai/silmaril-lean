module

public import Silmaril.Logic.Lem.Numeric.Vector.Defs
public import Silmaril.Logic.Lem.Pattern.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Vector

/-! # Positional semantics in every extension preserving the vector primitives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector

open Core (TypeModel Fragment Model Term TyEnv Env)

variable {T : TypeModel} {F : Fragment} {M : @Model (types T) F} {n d : Nat}
  {Γ : Core.Ctx n d} (V : @Pattern.Includes (types T) _ _ M (model T))

/-- Installing the two Lem builtins preserves unrelated nominal heads. -/
theorem types_other (D : TypeModel) (c : Core.TypeCtor) (hv : vectorHead ≠ c) (hb : bitHead ≠ c) :
    (types D).interpret c = D.interpret c := by
  rw [types, TypeModel.bind_other _ hv, TypeModel.bind_other _ hb]

private theorem bind_current (D : TypeModel) (c : Core.TypeCtor) : D.bind c (D.interpret c) = D := by
  cases D; unfold TypeModel.bind; congr 1
  funext d; split <;> subst_vars <;> rfl

/-- A datatype extension that kept the builtins can use the same model
for the numeric adapter, even when its fields contain vectors. -/
theorem types_eq (D : TypeModel) (hv : D.interpret vectorHead = meaning)
    (hb : D.interpret bitHead = fun _ _ => ⟨Bool, false⟩) : types D = D := by
  unfold types
  rw [← hb, bind_current, ← hv, bind_current]

theorem eval_build (δ : TyEnv n) (ρ : @Env _ _ (types T) δ Γ)
    (a : Core.Ty n) (w : Nat) (ts : Fin w → Term F Γ a) :
    letI := types T
    (build V.hom a w ts).eval M δ ρ = fun i => (ts i).eval M δ ρ :=
  Proofs.eval_build V δ ρ a w ts

theorem eval_get (δ : TyEnv n) (ρ : @Env _ _ (types T) δ Γ)
    (a : Core.Ty n) (w : Nat) (i : Fin w) :
    letI := types T
    ((get a w i).map V.hom).eval M δ ρ = fun xs => xs i := by
  simp only [Pattern.Includes.eval]
  rfl

theorem eval_sub (δ : TyEnv n) (ρ : @Env _ _ (types T) δ Γ)
    (a : Core.Ty n) (w start count : Nat) (fits : start + count ≤ w) :
    letI := types T
    ((sub a w start count fits).map V.hom).eval M δ ρ =
      fun xs i => xs (Pattern.sliceIndex start count fits i) := by
  simp only [Pattern.Includes.eval]
  rfl

/-- Expressions and patterns use the same specialized projections. -/
def family [@Pattern.Observations (types T)] (a : Core.Ty n) :
    letI := types T; Pattern.VectorFamily M n :=
  letI := types T
  { elem := a
    ty := vec a
    index w i :=
      { get := (get a w i).map V.hom
        select t := .app ((get a w i).map V.hom) t
        law _ _ _ := rfl }
    slice w s c h :=
      { get := (sub a w s c h).map V.hom
        select t := .app ((sub a w s c h).map V.hom) t
        law _ _ _ := rfl }
    ext _ _ _ _ h := by
      simp only [Term.value, eval_get] at h
      exact funext h
    slice_index _ _ _ _ _ _ _ := by simp only [Term.value, eval_get, eval_sub] }

/-- Suitable for the specialized pattern resolver's `vector?` field. -/
def info? [@Pattern.Observations (types T)] (t : Core.Ty n) :
    letI := types T; Option (Pattern.VectorInfo M t) :=
  letI := types T
  match t with
  | .named c ws args =>
    if h : vectorHead = c then
      let a := args (h ▸ (0 : Fin 1))
      let w := ws (h ▸ (0 : Fin 1))
      if e : vec a w = .named c ws args then some ⟨family V a, w, e⟩ else none
    else none
  | _ => none

end Silmaril.Logic.Lem.Numeric.Vector
