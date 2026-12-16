module

public import Silmaril.SSA.Refinement.Outer.Segment.Thms
public import Silmaril.SSA.Refinement.Guarded.Thms
import Silmaril.Proofs.SSA.Refinement.Outer.Det

/-!
# The original outer determinacy rule is sound

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

variable (H : Conditions I) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L Ld Lt : LTyR T.parts Γ l} {r t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ : Fx}

/-- The original choice premise suffices. Neither nonblocking annotation is needed. -/
theorem det_of_choice (ht : CValidRegT Lt t P) (eff : CEffReg H.eff Ld t P δ)
    (det : δ.has .det) (eq : CEqReg (H.outer T) L (CTm.choice r t) t P) :
    CEqReg (H.outer T) L r t P :=
  Proofs.det_of_choice H ht eff det eq

/-- The determinacy field of the actual outer equality semantics. -/
theorem detSound : (H.outer T).DetSound H.eff :=
  fun _ _ _ ht eff hd _ eq => det_of_choice H ht eff hd eq

end Ref.Guarded

end SSA.Interpreted
