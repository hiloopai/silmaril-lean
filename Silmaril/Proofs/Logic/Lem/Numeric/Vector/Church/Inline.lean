module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Inline
import Silmaril.Logic.Lem.Indreln.Binders.Thms
import Silmaril.Logic.Lem.Numeric.Vector.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs

open Core (Term Ref TypeModel TyEnv Ctx Fragment Model Val)
variable {n d : Nat} {F G : Fragment} {T U : TypeModel} {M : @Model (types T) F} {N : @Model U G}
  {Γ Δ : Ctx n d} {a : Core.Ty n} {f : Inline F G}

private theorem eval_cast (δ : TyEnv n) (σ : @Core.Env _ _ U δ Δ) {a b : Core.Ty n}
    (eq : a = b) (t : Term G Δ a) :
    letI := U
    (eq ▸ t : Term G Δ b).eval N δ σ = eq ▸ t.eval N δ σ := by
  cases eq; rfl

theorem eval_onTerm (δ : TyEnv n) (t : Term F Γ a) (code : Inline.On G (Lem.ToHOL.refs t))
    (sound : code.Sound M N δ)
    {h : Aligned Γ Δ} {ρ : @Core.Env _ _ (types T) δ Γ} {σ : @Core.Env _ _ U δ Δ}
    (env : EnvRel δ h ρ σ) :
    (relation T U δ a).rel (@Term.eval _ (types T) _ M δ _ _ _ t ρ)
      (@Term.eval _ U _ N δ _ _ _ (Inline.onTerm h t code) σ) := by
  induction t with
  | var i =>
    simp only [Inline.onTerm, eval_cast, Term.eval]
    exact env i
  | global r =>
    let _ := U
    rw [Inline.onTerm, Indreln.Binders.eval_rename]
    have e : ∀ x y : Core.Env δ Fin.elim0, x = y := fun _ _ => funext fun i => i.elim0
    rw [e (Indreln.Binders.Ren.pull _ σ) (fun i => i.elim0)]
    exact sound r _
  | bool => rfl
  | lam body ih =>
    intro x y xy
    exact ih code sound (Fin.cases xy (fun i => env i))
  | app u v hu hv =>
    exact hu _ (fun r hr => sound r (List.mem_append_left _ hr)) env
      (hv _ (fun r hr => sound r (List.mem_append_right _ hr)) env)

theorem vectors_sound (T U : TypeModel) : vectors.Sound (model T) (noGlobals U) := by
  intro n δ r
  obtain ⟨s, c, ts⟩ := r
  let _ := U
  let ρ : Core.Env δ Fin.elim0 := fun i => i.elim0
  cases c with
  | bitLit => rfl
  | empty => exact ⟨Fin.elim0, rfl, fun i => i.elim0⟩
  | cons w =>
    intro x y xy xs ys e
    obtain ⟨zs, rfl, hz⟩ := e
    let vs : Fin (w+1) → Val δ (translate (ts 0)) := Fin.cases y zs
    exact ⟨vs, eval_cons (a := translate (ts 0)) δ ρ zs y, Fin.cases xy hz⟩
  | get w i =>
    intro xs ys e
    obtain ⟨zs, rfl, hz⟩ := e
    change (relation T U δ (ts 0)).rel (xs i)
      ((get (translate (ts 0)) w i).eval (noGlobals U) δ ρ (encode _ _ _ zs))
    erw [eval_get (a := translate (ts 0)) δ ρ zs i]
    exact hz i
  | sub w lo k h =>
    intro xs ys e
    obtain ⟨zs, rfl, hz⟩ := e
    let index := Pattern.sliceIndex lo k h
    exact ⟨zs ∘ index, eval_gather δ ρ zs index, fun i => hz (index i)⟩

theorem data_sound (T U : TypeModel) : data.Sound (@Core.Data.model (types T)) (@Core.Data.model U) := by
  intro n δ r
  obtain ⟨s, c, ts⟩ := r
  cases c with
  | numeral => rfl
  | succ => exact fun {_ _} e => congrArg Nat.succ e
  | cond =>
    intro x y xy a b ab u v uv
    change (x : Bool) = y at xy
    subst y
    cases x <;> assumption
  | pair => exact fun {_ _} xy {_ _} uv => ⟨xy, uv⟩
  | fst => exact fun {_ _} xy => xy.1
  | snd => exact fun {_ _} xy => xy.2

end Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs
