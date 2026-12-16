module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Transform

/-! Represent an equivariant precondition by a pinned refined label. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open RestrictiveExits.Proofs (greatest_mono greatest_intro unroll diagonal sum_le)

def represent : (k : S.LTy) → (C : I.env Γ → Family W (I.lab k)) →
    (∀ (π : FinPerm 𝔸) γ, Carries π (C γ) (C (π • γ))) → LTyR I Γ k
  | .top, _, _ => .top
  | .arr A, C, h => .arr A ⟨fun y => C y.1 y.2, fun π y => h π y.1 y.2⟩ .none
  | .prod k m, C, h => .prod
      (represent k (fun γ x => C γ (.inl x)) (fun π γ x => h π γ (.inl x)))
      (represent m (fun γ x => C γ (.inr x)) (fun π γ x => h π γ (.inr x)))

theorem represent_at (C : I.env Γ → Family W (I.lab k)) (h) (γ) :
    (represent k C h).at γ = C γ := by
  induction k with
  | top => funext e; cases e
  | arr => rfl
  | prod k m ih ik =>
    funext e
    cases e with
    | inl x => exact congrFun (ih _ _) x
    | inr x => exact congrFun (ik _ _) x

variable (Sg : Specs I) (B : S.Ty) (L : LTyR I Γ l)

def lab (t : Lbl S Γ l k) : LTyR I Γ k :=
  represent k (fun γ => wp Sg B (embed I t) γ (L.at γ))
    (fun π γ => perm π _ γ (LTyR.at_smul_mem π L γ))

theorem lab_at (t : Lbl S Γ l k) (γ) : (lab Sg B L t).at γ = wp Sg B (embed I t) γ (L.at γ) :=
  represent_at _ _ _

def reg (r : Reg S Γ l) : Assn I Γ :=
  ⟨fun γ => wp Sg B (embed I r) γ (L.at γ) (),
    fun π γ => perm (Sg := Sg) (B := B) π (embed I r) γ (LTyR.at_smul_mem π L γ) ()⟩

theorem wk_at {A : S.Ty} (γ : I.env Γ) (a : I.ty A) : L.wk.at (γ, a) = L.at γ :=
  funext (L.at_wk _)

theorem prod_at (M : LTyR I Γ k) (γ) :
    (L.prod M).at γ = Sum.elim (L.at γ) (M.at γ) := by funext e; cases e <;> rfl

theorem lab_fix {m : S.LTy} (s : Lbl S Γ l k) (t : Lbl S Γ (.prod k m) m) :
    Admits Sg B (.prod (lab Sg B L s) (lab Sg B L (.fix s t))) (embed I t) (lab Sg B L (.fix s t)) := by
  intro γ
  simp only [entries, prod_at, lab_at, embed, wp]
  exact (unroll (fun _ _ h => mono (embed I t) γ (sum_le le_rfl h))).le

theorem lab_self (s : Lbl S Γ l k) : Admits Sg B L (embed I s) (lab Sg B L s) :=
  fun γ => (lab_at Sg B L s γ).le

theorem reg_self (r : Reg S Γ l) : Admits Sg B L (embed I r) (reg Sg B L r) :=
  fun _ _ => le_rfl

theorem sub (M : LTyR I Γ l) (h : ∀ γ, M.at γ ≤ L.at γ) : SubD L (M.set .none) := by
  induction L with
  | top => cases M; exact .top
  | arr => cases M; exact .arr (fun y => h y.1 y.2) (Fx.le_none _)
  | prod K N ih ik =>
    cases M
    exact .prod (ih _ (fun γ x => h γ (.inl x))) (ik _ (fun γ x => h γ (.inr x)))

theorem represent_set (C : I.env Γ → Family W (I.lab k)) (h) :
    (represent k C h).set .none = represent k C h := by
  induction k with
  | top | arr => rfl
  | prod k m ih ik => exact congrArg₂ LTyR.prod (ih _ _) (ik _ _)

theorem lab_set (s : Lbl S Γ l k) : (lab Sg B L s).set .none = lab Sg B L s :=
  represent_set _ _

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
