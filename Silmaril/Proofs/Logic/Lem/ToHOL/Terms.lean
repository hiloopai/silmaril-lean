module

public import Silmaril.Logic.Lem.ToHOL.Terms.Defs

public section

namespace Silmaril.Logic.Lem.ToHOL.Proofs

open Core

variable {F : Fragment} {n d k : Nat} {l : Layout n} {Γ : Ctx n d}
  {Δ : List HOLLight.Ty} {a : Ty n} {b : Binding F l} {t : Term F Γ a} {u : HOLLight.Tm}

theorem covers (e : Represents b k t u) (hc : ∀ i, Covers l.types (Γ i)) :
    Covers l.types a := by
  induction e with
  | var i => exact hc i
  | global h => exact b.covers (List.mem_of_getElem? h)
  | bool => exact List.nil_subset _
  | lam ha _ ih => exact covers_arr.mpr ⟨ha, ih (Fin.cases ha hc)⟩
  | app _ _ ih _ => exact (covers_arr.mp (ih hc)).2

theorem typed (e : Represents b k t u) (h : Fits l.types Γ Δ) (hk : k = Δ.length) :
    HOLLight.HasType l.sig Δ u (ty l.types a) := by
  induction e generalizing Δ with
  | var i =>
    subst_vars
    unfold var
    split
    · exact .bvar (h.lookup i ‹_›) (wellFormed (h.covers i))
    · exact .fvar _ (wellFormed (h.covers i))
  | global hr =>
    have hs := b.lookup hr
    rw [← ground]
    exact .const (.user hs (l.valid.lookup hs) rfl (by simp))
  | bool v =>
    cases v
    · exact .falsity
    · exact .truth
  | lam ha _ ih => exact .lam (wellFormed ha) (ih (h.push ha) (congrArg Nat.succ hk))
  | app _ _ ihf ihx => exact .app (ihf h hk) (ihx h hk)

variable {tm : TypeModel}

variable (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})
  (ν : HOLLight.FreeEnv (b.model M δ) ρ)

private theorem pull_push (h : Fits l.types Γ Δ) (ha : Covers l.types a)
    (η : HOLLight.BoundEnv (b.model M δ) ρ Δ) (x : Val δ a) :
    pull b M δ ρ (h.push ha) ν (η.extend (encode tm δ ρ ha x)) =
      (pull b M δ ρ h ν η).push x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (encode tm δ ρ ha).symm_apply_apply x
  · change pull b M δ ρ (h.push ha) ν _ j.succ = pull b M δ ρ h ν η j
    by_cases hj : j.val < Δ.length <;>
      simp [pull, Ctx.push, HOLLight.BoundEnv.extend, Nat.succ_sub_succ_eq_sub, hj] <;> rfl

private theorem eval_literal (η : HOLLight.BoundEnv (b.model M δ) ρ Δ) (v : Bool) :
    HOLLight.Eval (b.model M δ) ρ ν η (literal v) .bool (ULift.up v) := by
  cases v
  · have he : HOLLight.Carrier.falsity.{0} = ULift.up false :=
      HOLLight.Carrier.bool_ext (iff_of_false HOLLight.Carrier.not_truth_falsity Bool.false_ne_true)
    exact he ▸ HOLLight.Eval.falsity
  · have he : HOLLight.Carrier.truth.{0} = ULift.up true :=
      HOLLight.Carrier.bool_ext (iff_of_true HOLLight.Carrier.truth_truth rfl)
    exact he ▸ HOLLight.Eval.truth

theorem eval (e : Represents b k t u) (h : Fits l.types Γ Δ) (hk : k = Δ.length)
    (η : HOLLight.BoundEnv (b.model M δ) ρ Δ) :
    HOLLight.Eval (b.model M δ) ρ ν η u (ty l.types a)
      (encode tm δ ρ (covers e h.covers) (t.eval M δ (pull b M δ ρ h ν η))) := by
  induction e generalizing Δ with
  | var i =>
    subst_vars
    simp only [Term.eval, pull, Equiv.apply_symm_apply, var]
    by_cases hi : i.val < Δ.length <;> simp only [hi, ↓reduceIte, ↓reduceDIte]
    · exact .bvar η (h.lookup i hi) (wellFormed (h.covers i))
    · exact .fvar η _ (wellFormed (h.covers i))
  | global hr => exact .const η (b.eval_global M δ ρ hr)
  | bool v => exact eval_literal M δ ρ ν η v
  | lam ha ht ih =>
    refine .lam (wellFormed ha) fun y => ?_
    obtain ⟨x, rfl⟩ := (encode tm δ ρ ha).surjective y
    rw [encode_apply]
    have hv := ih (h.push ha) (congrArg Nat.succ hk) (η.extend (encode tm δ ρ ha x))
    rw [pull_push] at hv
    exact hv
  | app hf hx ihf ihx =>
    have hv := HOLLight.Eval.app (ihf h hk η) (ihx h hk η)
    rw [encode_apply] at hv
    exact hv

theorem pull_onto (h : Fits l.types Γ []) :
    Function.Surjective (fun ν => pull b M δ ρ h ν .empty) := by
  classical
  intro ξ
  let ν : HOLLight.FreeEnv (b.model M δ) ρ := fun j A =>
    if hj : j < d then
      if he : ty l.types (Γ ⟨j, hj⟩) = A then
        he ▸ encode tm δ ρ (h.covers ⟨j, hj⟩) (ξ ⟨j, hj⟩)
      else Classical.choice inferInstance
    else Classical.choice inferInstance
  refine ⟨ν, funext fun i => ?_⟩
  simp [pull, ν, i.isLt]

end Silmaril.Logic.Lem.ToHOL.Proofs
