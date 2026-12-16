module

public import Silmaril.SSA.Refinement.Outer.Designated.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms
import Silmaril.Proofs.SSA.Refinement.Outer.Runs

/-!
# Outer determinacy for SC equality on runs

Neel Krishnaswami’s *ssa-v2*, concurrent theorems T2–T3 at
`aec6fb553e800aebde68380dab7b86ef6da49fba`, asks for `DetSound` on
five observations. This Silmaril proof uses the designated semantics
and is independent of the choice of thread laws. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Ref.Guarded

variable {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L Ln Lt Ld : LTyR T.parts Γ l}
  {r t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ δ' : Fx}

include h0

/-- A four-observation choice premise suffices for five-observation equality.
The upper region must be total and deterministic. Only the lower one needs the
nonblocking effect. I0 concerns the base actions of the model. -/
theorem det_poolR_of_pool (low : CEffReg (EffSem.std he hi hw hl) Ln r P δ) (nb : δ.has .nb)
    (ht : CValidRegT Lt t P) (high : CEffReg (EffSem.std he hi hw hl) Ld t P δ') (dt : δ'.has .det)
    (eq : CEqReg (EqSem.pool T he hi hw hl) L (CTm.choice r t) t P) :
    CEqReg (EqSem.poolR T he hi hw hl) L r t P :=
  Proofs.det_poolR_of_pool he hi hw hl h0 low nb ht high dt eq

/-- Discharge the exact outer determinacy predicate for the order on runs. -/
theorem poolR_detSound : (EqSem.poolR T he hi hw hl).DetSound (EffSem.std he hi hw hl) :=
  fun _ low nb ht high dt _ eq =>
    det_poolR_of_pool he hi hw hl h0 low nb ht high dt (ceqReg_pool_of_poolR he hi hw hl eq)

end Ref.Guarded

namespace SC.Std

open _root_.SSA.Std

/-- The five standard heap actions satisfy I0. No hypothesis on derivations or laws. -/
theorem detSoundR_std : (poolEqR 𝔸).DetSound (effSem 𝔸) :=
  Ref.Guarded.poolR_detSound equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked

end SC.Std

end SSA.Designated
