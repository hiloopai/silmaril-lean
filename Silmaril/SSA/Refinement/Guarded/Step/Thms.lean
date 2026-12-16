module

public import Silmaril.SSA.Refinement.Guarded.Defs
import Silmaril.Proofs.SSA.Refinement.Guarded.Step

/-!
# One outer step of Neel Krishnaswami's interpreted SC calculus
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- Compose admissible outer steps with independently justified extensions. -/
theorem step_sound {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
    (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax) {j : CJudg T 𝓔} {c : CRuleD16}
    (hc : Allowed j c) (h : CStep Sg 𝓔 Ax (fun i => i.Sem (fun _ => H.outer T) H.eff) c j) :
    j.Sem (fun _ => H.outer T) H.eff :=
  Proofs.step H inputs hc h

end Ref.Guarded

end SSA.Interpreted
