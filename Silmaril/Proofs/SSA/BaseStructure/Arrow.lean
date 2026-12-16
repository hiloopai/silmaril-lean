module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Inv
import Silmaril.Proofs.SSA.BaseStructure.Cut
import Silmaril.Proofs.SSA.BaseStructure.Value
import Silmaril.Proofs.SSA.BaseStructure.RegBeta

/-!
# Function β and effect bounds

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

variable {μ : Mode} {l k : S.LTy} {L : LTyR I Γ l}

/-- A typing with at least the behavioral predicates requested by the jump. -/
private def Bounded (Sg : Specs I) (𝓔 : EffAlg I) (μ : Mode) (L : LTyR I Γ l)
    (r : RTm I Γ l .reg) (P : Assn I Γ) (φ : Fx) :=
  ∃ ε, Der Sg 𝓔 (.reg μ L r P ε) ∧ (𝓔.fx ε).le φ

private theorem both_le {a b c d : Fx} (h : a.le c) (h' : b.le d) :
    (a.both b).le (c.both d) :=
  Fx.le_iff.mpr fun _ hp => Fx.has_both.mpr
    ⟨h.has (Fx.has_both.mp hp).1, h'.has (Fx.has_both.mp hp).2⟩

private theorem combine (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    {r : RTm I Γ l .reg} {P₁ P₂ Q : Assn I Γ} {a b φ : Fx}
    (h₁ : Bounded Sg 𝓔 μ L r P₁ a) (h₂ : Bounded Sg 𝓔 μ L r P₂ b)
    (hq : Q.Entails (P₁.or P₂)) (hf : (a.both b).le φ) : Bounded Sg 𝓔 μ L r Q φ := by
  obtain ⟨e, h, he⟩ := h₁
  obtain ⟨e', h', he'⟩ := h₂
  refine ⟨𝓔.join e e', .conseq (.or (.subEffectReg h (s.left _ _ _))
    (.subEffectReg h' (s.right _ _ _))) hq, ?_⟩
  rw [z.join]
  exact (both_le he he').trans hf

private theorem hideBinder (z : ArrowBounds 𝓔)
    {A : S.Ty} {r : RTm I Γ l .reg} {P : Assn I (A :: Γ)} {Q : Assn I Γ} {a φ : Fx}
    (h : Bounded Sg 𝓔 μ L.wk r.wk P a) (hq : Q.Entails P.ex) (hf : a.le φ) :
    Bounded Sg 𝓔 μ L r Q φ := by
  obtain ⟨e, ht, he⟩ := h
  obtain ⟨d, hd, hd'⟩ := z.bound P e
  exact ⟨d, .conseq (.exReg (.subEffectReg ht hd)) hq, hd'.trans (he.trans hf)⟩

private def LambdaBody (Sg : Specs I) (𝓔 : EffAlg I) (μ : Mode) (L : LTyR I Γ l) :
    {k : S.LTy} → RTm I Γ l (.lab k) → LTyR I Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ (v : Tm S .pure Γ A) (Q : Assn I Γ),
      Q.Entails (P.subst v) → Bounded Sg 𝓔 μ L (r.subst₁ v) Q φ
  | _, _, _ => True

private theorem lambdaBody (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : GenLab Sg Regular (On Sg 𝓔 Regular) μ L t M) : LambdaBody Sg 𝓔 μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨P₀, ε₀, rfl, h₀⟩ := lam_inv hc hs
    cases hM with
    | arr hP hφ =>
      intro v Q hQ
      have h₁ := der_single s.values (toDer h₀) rfl v
      simp only [subst, ctx, LTyR.substS_wk_cons, LTyR.substS_id] at h₁
      refine ⟨_, .conseq (.narrowReg (toMode_reg h₁ hμ) hL) (fun γ w hw => ?_), ?_⟩
      · show w ∈ P₀.sat (I.substEnv (Subst.id Γ) γ, I.val v γ)
        rw [I.substEnv_id]
        exact hP _ (hQ γ hw)
      · rw [s.values.fx]
        exact hφ
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    cases M₁ with
    | arr _ P₁ φ₁ =>
      cases M₂ with
      | arr _ P₂ φ₂ =>
        cases hM with
        | arr hP hφ =>
          intro v Q hQ
          exact combine s z (ih₁ v (Q.and (P₁.subst v)) fun _ _ hw => hw.2)
            (ih₂ v (Q.and (P₂.subst v)) fun _ _ hw => hw.2)
            (fun γ _ hw => (hP _ (hQ γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩) hφ
  | @ex Γ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    cases M₀ with
    | arr _ P₀ φ₀ =>
      cases hM with
      | arr hP hφ =>
        intro v Q hQ
        have hh := ih (v.ren Ren.wk) (Q.wk.and (P₀.subst (v.ren Ren.wk))) fun _ _ hw => hw.2
        rw [subst₁_wk] at hh
        refine hideBinder z hh (fun γ w hw => ?_) hφ
        obtain ⟨y, hy⟩ := hP _ (hQ γ hw)
        refine ⟨y, hw, ?_⟩
        show w ∈ P₀.sat ((γ, y), I.val (v.ren Ren.wk) (γ, y))
        rw [Model.val_wk']
        exact hy

private inductive JumpBeta : RTm I Γ l .reg → RTm I Γ l .reg → Prop
  | jump {A : S.Ty} (r : RTm I (A :: Γ) l .reg) (v : Tm S .pure Γ A) :
      JumpBeta (.app (.lam r) v) (r.subst₁ v)

private theorem jump_wk {r t : RTm I Γ l .reg} (h : JumpBeta r t) (A : S.Ty) :
    JumpBeta (r.wk (A := A)) t.wk := by
  cases h
  rw [← subst₁_wk]
  exact .jump _ _

private theorem jump_gen (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    {r t : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ} (b : JumpBeta r t)
    (h : GenReg Sg Regular (On Sg 𝓔 Regular) μ L r P ε) :
    Bounded Sg 𝓔 μ L t P (𝓔.fx ε) := by
  induction h with
  | rule _ _ hc hs hm hl hp he =>
    cases b with
    | jump r v =>
      obtain ⟨P₀, φ, rfl, hφ, ht⟩ := app_inv hc hs
      obtain ⟨d, hd, hf⟩ := lambdaBody s z (regular_gen s ht) v _ hp
      exact ⟨d, .narrowReg (toMode_reg hd hm) hl, hf.trans (hφ.trans (𝓔.fx_le he))⟩
  | or _ _ hp ih₁ ih₂ =>
    exact combine s z (ih₁ b) (ih₂ b) hp (Fx.le_iff.mpr fun _ hf => Fx.has_both.mpr ⟨hf, hf⟩)
  | ex _ hp ih =>
    exact hideBinder z (ih (jump_wk b _)) hp (𝓔.fx_wk _)
  | bot hp =>
    exact ⟨_, .conseq (.subEffectReg .bot (s.order.one_le _ _)) hp, Fx.le_refl _⟩

variable {A : S.Ty} {r : RTm I (A :: Γ) l .reg} {v : Tm S .pure Γ A} {P : Assn I Γ} {ε : 𝓔.E Γ}

/-- S7 for ⇒-β. Every predicate requested by the jump holds of the reduct's effect. -/
theorem arr_beta (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    (h : On Sg 𝓔 Regular (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ d, Der Sg 𝓔 (.reg μ L (r.subst₁ v) P d) ∧ (𝓔.fx d).le (𝓔.fx ε) :=
  jump_gen s z (.jump r v) (regular_gen s h)

/-- If meanings reflect the order at the precondition, retain the original effect. -/
theorem arr_beta_exact (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    (he : ∀ d, (𝓔.fx d).le (𝓔.fx ε) → 𝓔.le P d ε)
    (h : On Sg 𝓔 Regular (.reg μ L (.app (.lam r) v) P ε)) :
    Der Sg 𝓔 (.reg μ L (r.subst₁ v) P ε) := by
  obtain ⟨d, ht, hf⟩ := arr_beta s z h
  exact .subEffectReg ht (he d hf)

/-- ⇒-β needs only the left typing, even without order reflection. -/
theorem arr_beta_eq (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    (h : On Sg 𝓔 Regular (.reg .part L (.app (.lam r) v) P ε)) :
    Der Sg 𝓔 (.eqReg L (.app (.lam r) v) (r.subst₁ v) P) := by
  obtain ⟨_, ht, _⟩ := arr_beta s z h
  exact .arrBeta (toDer h) ht

end SSA.BaseStructure.Proofs
