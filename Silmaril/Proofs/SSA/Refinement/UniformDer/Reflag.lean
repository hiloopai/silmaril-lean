module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSound.Thms

/-!
# Changing the equation flag in a proof tree

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}

namespace Proofs

private def reflag : CJudg T 𝓔 → CJudg T 𝓔
  | .eqLab _ L u v M => .eqLab false L u v M
  | .eqReg _ L u v P => .eqReg false L u v P
  | j => j

private theorem go (no : ¬ R true .law) {j : CJudg T 𝓔} (d : CDerOn Sg 𝓔 Ax R j) :
    CDer Sg 𝓔 Ax (reflag j) := by
  induction d with
  | @law b =>
    cases b
    · apply CDer.law
      · assumption
      · exact fun j x => (‹∀ j, _ → CDerOn Sg 𝓔 Ax R j› j x).toCDer
      · assumption
      · assumption
    · exact (no ‹_›).elim
  | _ => rule_by_tag SSA.Designated.Ref.CDer <;> assumption

theorem reflag_inner (no : ¬ R true .law) {j : CEqJ T} (d : CDerOn Sg 𝓔 Ax R (j.judg true)) :
    CDer Sg 𝓔 Ax (j.judg false) := by
  cases j <;> exact go no d

end Proofs

end SSA.Designated.Ref.UniformDer
