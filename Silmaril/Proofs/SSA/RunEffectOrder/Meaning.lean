module

public import Silmaril.SSA.RunContexts.Thms
public import Silmaril.SSA.RunEffectRules.LabelContext.Thms
public import Silmaril.SSA.RunEffectSound.Defs
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms

/-! Neel Krishnaswami's simultaneous SC judgment at `91606423ed9193770e48350c67aa21fd6071f21c`.
These Silmaril corollaries use his frozen rule syntax and the SC heap. -/

public section

namespace SSA.RunEffects

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open scoped ProdAlg

namespace Judgment.Proofs

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {j : CJudg T 𝓔}

/-- The two interpretations agree at every judgment, including both
flags of an equation. No assumption about primitive laws is needed. -/
theorem semOrder_iff (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) :
    Meaning j ↔ j.SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) := by
  cases j with
  | reg μ => cases μ <;> exact Reserved.Reg.author_iff
  | lab μ => cases μ <;> exact Reserved.Lab.author_iff
  | eqReg => rfl
  | eqLab => rfl

/-- To use T4 and substitution with other equation models, it is
enough that the relation at the equation's flag implies refinement.
At a typing the two interpretations already have the same clauses. -/
theorem of_inOrder {E : Bool → SSA.SC.EqSemRuns T} (h : j.SemOrder E)
    (sub : ¬ j.IsTy → (E j.flag).InOrder) : Meaning j := by
  cases j with
  | reg μ => cases μ <;> exact Reserved.Reg.author_iff.mpr h
  | lab μ => cases μ <;> exact Reserved.Lab.author_iff.mpr h
  | eqReg b =>
    intro γ q mem D hg hq
    have ord : (E b).InOrder := sub id
    have a := h γ q mem D hg hq
    have a' := (E b).symm a
    exact ⟨(E b).valid a, (E b).valid a', ord a, ord a'⟩
  | eqLab b =>
    intro γ e q mem D hg hq
    have ord : (E b).InOrder := sub id
    have a := h γ e q mem D hg hq
    have a' := (E b).symm a
    exact ⟨(E b).valid a, (E b).valid a', ord a, ord a'⟩

variable {Γ : Ctx S} {ξ : Comp Γ} {k l : S.LTy} {L : LTyR T.parts Γ l}
  {N : LTyR T.parts Γ k} {t v : CTm T Γ ξ l (.lab k)} {b : Bool}

/-- Each invocation of a label may supply its own incoming value. -/
theorem label_context (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (eq : (CJudg.eqLab (𝓔 := 𝓔) b L t v N).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl)) :
    RunContexts.CtxEq I.Mt T.sem (Label.ty L N) ∅ (Label.fill t) (Label.fill v) :=
  let e : PoolRelRuns.Lab L t v N := eq
  RunContexts.ctxEq hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    T.sem_smul (Model.mt_not_blocked h0) (Label.valid_iff.mpr e.valid) (Label.valid_iff.mpr e.symm.valid)
    (fun k a D p ss sa sp mem =>
      ⟨Label.le_iff.mpr e.le k a D p ss sa sp mem, Label.le_iff.mpr e.symm.le k a D p ss sa sp mem⟩)

end Judgment.Proofs

end SSA.RunEffects
