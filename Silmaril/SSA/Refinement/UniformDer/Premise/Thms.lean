module

public import Silmaril.SSA.Refinement.UniformDer.Premise.Defs
public import Silmaril.SSA.Refinement.UniformDer.Reflag.Thms
import Silmaril.Proofs.SSA.Refinement.UniformDer.Inner

/-!
# The projected round has no inner proof

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.UniformDer

open Nom Pool
open _root_.SSA.Ref _root_.SSA.Designated.SC _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg

open Uniform
open scoped PoolTraces.Uniformity

/-- An outer pool equation need not hold at its type, even on closed terms. -/
theorem inner_separation : premise.Holds Labels.equality ∧ ¬ premise.Holds inner :=
  ⟨Labels.roundEq, Proofs.not_inner⟩

variable {Sg : Designated.Ref.Specs model.toInterpretation} {𝓔 : Designated.Ref.CEffAlg thr}
  {R : Bool → CRuleD16 → Prop} {Ax : Designated.Ref.CAx thr}

/-- Even unrestricted *inner* derivations cannot establish the square.
The input contracts are exactly those of Krishnaswami's inner soundness theorem. -/
theorem not_derivable_inner
    (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (he : 𝓔.ActValid)
    (ha : ∀ {Γ : Ctx language} {ξ : Comp Γ} {l : language.LTy}
       {L : Designated.Ref.LTyR thr.parts Γ l} {a b : Designated.Ref.CTm thr Γ ξ l .reg}
       {P : Designated.Ref.CAssn thr Γ}, Ax L a b P → CValidReg L a P → CValidReg L b P → TEqAt L a b P) :
    ¬ Designated.Ref.CDerOn Sg 𝓔 Ax R (premise.judg false) :=
  fun d => inner_separation.2
    (Designated.Ref.CDerOn.eq_sound_teq equivariant noInvent w1 localAct hs he ha d)

/-- No extra region equations. All built-in rules are enabled. -/
theorem noExtra_inner (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (he : 𝓔.ActValid) :
    ¬ Designated.Ref.CDerOn Sg 𝓔 noExtra (fun _ _ => True) (premise.judg false) :=
  not_derivable_inner hs he (fun h => h.elim)

/-- A proof with the outer flag requires the outer law rule, even if
unrestricted uniformity itself is enabled. -/
theorem not_derivable_without_outer_law (no : ¬ R true .law)
    (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (he : 𝓔.ActValid)
    (ha : ∀ {Γ : Ctx language} {ξ : Comp Γ} {l : language.LTy}
       {L : Designated.Ref.LTyR thr.parts Γ l} {a b : Designated.Ref.CTm thr Γ ξ l .reg}
       {P : Designated.Ref.CAssn thr Γ}, Ax L a b P → CValidReg L a P → CValidReg L b P → TEqAt L a b P) :
    ¬ Designated.Ref.CDerOn Sg 𝓔 Ax R (premise.judg true) :=
  fun d => not_derivable_inner hs he ha
    (Designated.Ref.UniformDer.reflag_inner no d).toOn

end SSA.Refinement.UniformDer
