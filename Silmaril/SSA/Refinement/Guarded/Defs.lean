module

public import Silmaril.SSA.Refinement.Guarded.Laws.Thms

/-!
# Guarded derivations in the interpreted SC calculus

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- Apply the share test only at an outer law leaf. Inherited
equations may also enter through the inner calculus. -/
def LawGuard {𝓔 : CEffAlg T} : CJudg T 𝓔 → Prop
  | .eqReg _ _ x y P => ¬ ThreadAxioms.Unguarded x y P
  | _ => True

/-- Outer steps of the repaired calculus. Ordinary loop congruence
and name-preserving uniformity are both included. -/
def Allowed {𝓔 : CEffAlg T} (j : CJudg T 𝓔) (c : CRuleD16) : Prop :=
  j.flag = true ∧ c ≠ .det ∧ c ≠ .fixUnif ∧ (c = .law → LawGuard j)

/-- A proof tree over Krishnaswami's actual one-step rules. The
premise family X in `next` may contain only judgements already
derived. Typings and inner equations use the full original rules.
Only inner equations can transfer effects. -/
inductive Der (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T) :
    CJudg T 𝓔 → Prop
  | base {j} : j.flag = false → CDer Sg 𝓔 Ax j → Der Sg 𝓔 Ax j
  | inner {e : CEqJ T} : CEq Sg 𝓔 Ax false e → Der Sg 𝓔 Ax (e.judg true)
  | next {j c} {X : CJudg T 𝓔 → Prop} : Allowed j c →
      CStep Sg 𝓔 Ax X c j → (∀ i, X i → Der Sg 𝓔 Ax i) → Der Sg 𝓔 Ax j

/-- Guarded, interpreted equations between regions or labels. -/
abbrev Equation (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T)
    (e : CEqJ T) : Prop :=
  Der Sg 𝓔 Ax (e.judg true)

/-- The signature and input axioms satisfy the inherited SC contracts. -/
structure Inputs (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T) : Prop where
  specs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)
  actions : 𝓔.ActValid
  typed : TypedInput Ax

end Ref.Guarded

end SSA.Interpreted
