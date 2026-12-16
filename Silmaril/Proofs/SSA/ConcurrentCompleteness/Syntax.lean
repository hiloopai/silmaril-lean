module

public import Silmaril.SSA.Krishnaswami.Conc.Ctx.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Thms

/-! Erasure through Krishnaswami's region and label contexts. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ Γ : Ctx S} {l₀ l : S.LTy}
  {r r' : CTm T Γ₀ l₀ .reg}

private def Same (T : ThrModel I) (l : S.LTy) : (p : S.CTy) → CSem T l p → CSem T l p → Prop
  | .reg, c, c' => Tree.forget c = Tree.forget c'
  | .lab _, f, f' => ∀ e, Tree.forget (f e) = Tree.forget (f' e)

private theorem same_plug {p : S.CTy} (h : ∀ γ, Tree.forget (r.den γ) = Tree.forget (r'.den γ))
    (C : CCtx T Γ₀ l₀ Γ l p) (γ : I.env Γ) :
    Same T l p ((C.plug r).den γ) ((C.plug r').den γ) := by
  induction C
  case hole => exact h γ
  case pairL C s ih => intro e; cases e <;> first | rfl | exact ih _ _
  case pairR t C ih => intro e; cases e <;> first | rfl | exact ih _ _
  case caseL v C s ih =>
    simp only [CCtx.plug, CTm.den]
    cases I.val v γ <;> first | rfl | exact ih _
  case caseR v s C ih =>
    simp only [CCtx.plug, CTm.den]
    cases I.val v γ <;> first | rfl | exact ih _
  case sletL C t ih =>
    cases ‹S.CTy› <;> simp only [Same] at ih <;>
      simp only [Same, CCtx.plug, CTm.den, Tree.forget_bind, ih, implies_true]
  case sletR t C ih =>
    cases ‹S.CTy› <;> simp only [Same] at ih <;>
      simp only [Same, CCtx.plug, CTm.den, Tree.forget_bind, ih, implies_true]
  all_goals simp only [Same] at *
  all_goals simp only [CCtx.plug, CTm.den, Tree.forget_bind, Tree.forget_dagger, implies_true, *]
  all_goals
    congr 1
    funext b
    cases b <;> simp only [Tree.forget_bind, *]

theorem forget_context (h : ∀ γ, Tree.forget (r.den γ) = Tree.forget (r'.den γ))
    (C : CCtx T Γ₀ l₀ Γ l .reg) (γ : I.env Γ) :
    Tree.forget ((C.plug r).den γ) = Tree.forget ((C.plug r').den γ) :=
  same_plug h C γ

end SSA.ConcurrentCompleteness.Proofs
