module

public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundRunsOrder.Defs

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/TotClSound.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Guarded hereditary validity discharges the total read-only obligation. -/
theorem scTotCl_roInvTotAtR (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    SafeRel.RoInvTotAtR (V5f8fd950.Ref.scTotCl T) :=
  fun hv he hro hlf φ => V99f14096.Ref.scTotCl_roInvAtR hE hI hW1 hL hlf hv he hro φ

end SSA.V029ee33c.Ref
