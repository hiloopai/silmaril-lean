module

public import Silmaril.SSA.Refinement.Guarded.Defs

/-!
# Adding determinacy to the guarded SC proof trees

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- Admit the original determinacy step anywhere in a guarded proof
tree. Typings and inner equations keep the original rules. -/
inductive DerDet (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T) :
    CJudg T 𝓔 → Prop
  | guarded {j} : Der Sg 𝓔 Ax j → DerDet Sg 𝓔 Ax j
  | next {j c} {X : CJudg T 𝓔 → Prop} : (Allowed j c ∨ (j.flag = true ∧ c = .det)) →
      CStep Sg 𝓔 Ax X c j → (∀ i, X i → DerDet Sg 𝓔 Ax i) → DerDet Sg 𝓔 Ax j

abbrev EquationDet (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T)
    (e : CEqJ T) : Prop :=
  DerDet Sg 𝓔 Ax (e.judg true)

end Ref.Guarded

end SSA.Interpreted
