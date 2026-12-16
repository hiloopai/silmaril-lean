module

public import Silmaril.SSA.ExecGhost.Syntax.Defs

/-! # Exact domain and action preservation of scoped erasure in *ssa-v2* -/

public section

namespace SSA.ExecGhost.Proofs

open Nom Ref

variable {S : Sig} {Γ Δ : Ctx S} {s : Scope Γ Δ} {A : S.Ty}

theorem scope_inv (s : Scope Γ Δ) : PRen.Inv s.embed s.drop := by
  induction s with
  | all => exact fun _ _ => rfl
  | keep _ ih => exact ih.lift
  | ghost _ ih => exact fun _ x => ih x

theorem scope_sec (s : Scope Γ Δ) : PRen.Sec s.drop s.embed := by
  induction s with
  | all => exact fun _ _ _ h => Option.some.inj h.symm
  | keep _ ih => exact ih.lift
  | ghost _ ih =>
    intro A x y e
    cases x with
    | z => cases e
    | s x => exact congrArg Var.s (ih x y e)

theorem computational_iff (v : Tm S .pure Γ A) (s : Scope Γ Δ) :
    (v.pren s.drop).isSome ↔ Computational s v := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, v.ren_of_pren _ _ (scope_sec s) w hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, w.pren_ren _ _ (scope_inv s)⟩

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {l : S.LTy} {P : S.CTy}

theorem operand_eq {v : Tm S .pure Γ A} {w : Tm S .pure Δ A}
    (h : v.pren s.drop = some w) (γ : I.env Γ) :
    I.val v γ = I.val w (I.renEnv s.embed γ) := by
  rw [← v.ren_of_pren _ _ (scope_sec s) w h, I.val_ren]

theorem env_ghost (s : Scope Γ Δ) (γ : I.env Γ) (a : I.ty A) :
    I.renEnv (s.ghost (A := A)).embed (γ, a) = I.renEnv s.embed γ := by
  apply I.env_ext
  intro B x
  rw [I.var_renEnv, I.var_renEnv]
  rfl

private theorem some_two {X Y Z : Type} (u : Option X) (v : Option Y) (f : X → Y → Z) :
    (u.bind fun a => v.map (f a)).isSome ↔ u.isSome ∧ v.isSome := by
  cases u <;> cases v <;> simp

private theorem some_three {X Y Z R : Type} (u : Option X) (v : Option Y) (w : Option Z)
    (f : X → Y → Z → R) :
    (u.bind fun a => v.bind fun b => w.map (f a b)).isSome ↔ u.isSome ∧ v.isSome ∧ w.isSome := by
  cases u <;> cases v <;> cases w <;> simp

/-- Exactly the terms of the separated language have an erasure. -/
theorem erase_defined (r : CTm T Γ l P) (s : Scope Γ Δ) :
    (eraseScoped r s).isSome ↔ Separated r s := by
  induction r generalizing Δ <;>
    simp only [eraseScoped, Separated, some_three, some_two, Option.isSome_map,
      Option.isSome_some, Option.isSome_none, Bool.false_eq_true, computational_iff, *]

/-- All actions surviving the check are kept, including specification
actions. The output has no observation or retired ghost formers. -/
theorem erase_admits (act : S.EOp → Prop) {r : CTm T Γ l P} {u : CTm (unmarked T) Δ l P}
    (h : eraseScoped r s = some u) : Admits act False u ↔ Admits act True r := by
  induction r generalizing Δ <;>
    simp only [eraseScoped, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at h
  case stoup | top => subst u; rfl
  case observe ih => simpa only [Admits, true_and] using ih h
  case abort => obtain ⟨_, _, rfl⟩ := h; rfl
  case fst ih | snd ih | lam ih | newlock ih =>
    obtain ⟨_, hr, rfl⟩ := h
    simpa only [Admits] using ih hr
  case pair ih ik | fix ih ik | slet ih ik | fork ih ik =>
    obtain ⟨_, hr, _, ht, rfl⟩ := h
    exact and_congr (ih hr) (ik ht)
  case app ih =>
    obtain ⟨_, ht, _, _, rfl⟩ := h
    exact ih ht
  case op ih =>
    obtain ⟨_, _, _, hr, rfl⟩ := h
    exact and_congr Iff.rfl (ih hr)
  case «case» ih ik =>
    obtain ⟨_, _, _, hr, _, ht, rfl⟩ := h
    exact and_congr (ih hr) (ik ht)
  case let_ ih | letpair ih | join ih | detach ih | acquire ih | release ih | destroy ih =>
    obtain ⟨_, _, _, hr, rfl⟩ := h
    simpa only [Admits] using ih hr

theorem separated_current {r : CTm T Γ l P} (ok : Separated r s) :
    Admits (fun _ => True) True r := by
  induction r generalizing Δ <;> simp only [Separated, Admits, true_and] at ok ⊢ <;> grind only

end SSA.ExecGhost.Proofs
