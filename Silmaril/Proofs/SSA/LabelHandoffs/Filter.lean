module

public import Silmaril.SSA.LabelHandoffs.Defs

@[expose] public noncomputable section
namespace SSA.LabelHandoffs.Proofs
open Ref Nom SSA.Std BaseStructure BasePreservation.Escape SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
    {A : sig.Ty} {σ : Subst Γ Δ} {b : Bool}

variable (D : Names N Γ) (L M : LTyR (model N) Γ l)

theorem sub {L M : LTyR (model N) Γ l} (h : SubD L M) : SubD (D.inputs L) (D.inputs M) := by
  induction h with
  | arr h b => exact .arr (fun δ _ w => ⟨h δ w.1, w.2⟩) b
  | prod _ _ a b => exact .prod a b
  | top => exact .top

theorem relax : SubD L (D.inputs L) := by
  induction L with
  | arr => exact .arr (fun _ _ h => h.1) (Fx.le_refl _)
  | prod _ _ a b => exact .prod a b
  | top => exact .top

theorem set (φ : Fx) : D.inputs (L.set φ) = (D.inputs L).set φ := by
  induction L with
  | arr | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem seq (φ : Fx) : D.inputs (L.seq φ) = (D.inputs L).seq φ := by
  induction L with
  | arr | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem weak : D.wk.inputs (L.wk (A := A)) = (D.inputs L).wk := by
  induction L with
  | arr | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem union : D.inputs (L.meet M) = (D.inputs L).meet (D.inputs M) := by
  induction L with
  | top => cases M; rfl
  | prod _ _ a b => cases M; exact congrArg₂ LTyR.prod (a _) (b _)
  | arr A P φ =>
    cases M with
    | arr _ Q ψ =>
      apply congrArg (fun R => LTyR.arr A R (φ.both ψ))
      apply Assn.ext
      intro δ
      ext w
      exact or_and_right

theorem star (F : Assn (model N) Γ) : D.inputs (L.star F) = (D.inputs L).star F := by
  induction L with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr A P φ =>
    apply congrArg (fun R => LTyR.arr A R φ)
    apply Assn.ext
    intro δ
    ext w
    constructor
    · rintro ⟨⟨a, f, ha, hf, j⟩, h⟩
      exact ⟨a, f, ⟨ha, h⟩, hf, j⟩
    · rintro ⟨a, f, ⟨ha, h⟩, hf, j⟩
      exact ⟨⟨a, f, ha, hf, j⟩, h⟩

theorem hide (K : LTyR (model N) (A :: Γ) k) : D.inputs K.ex = (D.wk.inputs K).ex := by
  induction K with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr B P φ =>
    apply congrArg (fun R => LTyR.arr B R φ)
    apply Assn.ext
    intro δ
    ext w
    constructor
    · rintro ⟨⟨x, h⟩, e⟩; exact ⟨x, h, e⟩
    · rintro ⟨x, h, e⟩; exact ⟨⟨x, h⟩, e⟩

theorem lower (K : LTyR (model N) (A :: Γ) k) (ρ : (model N).ty A → (model N).ty A → Prop)
    (hρ : ∀ (π : FinPerm N) m n, ρ m n → ρ (π • m) (π • n)) :
    D.wk.inputs (K.lower ρ hρ) = (D.wk.inputs K).lower ρ hρ := by
  induction K with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr B P φ =>
    apply congrArg (fun R => LTyR.arr B R φ)
    apply Assn.ext
    intro δ
    ext w
    constructor
    · rintro ⟨⟨x, y, h⟩, e⟩; exact ⟨x, y, h, e⟩
    · rintro ⟨x, y, h, e⟩; exact ⟨⟨x, y, h⟩, e⟩

end SSA.LabelHandoffs.Proofs
