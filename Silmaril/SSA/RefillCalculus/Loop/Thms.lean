module

public import Silmaril.SSA.RefillCalculus.Core.Thms
public import Silmaril.SSA.AddressSimulation.Validity.Thms

import Silmaril.Proofs.SSA.RefillCalculus.Loop

/-! Consequences of the vacated-space rule for M9. The premise and
typings can all be proofs in Neel Krishnaswami's original calculus. -/

public section

namespace SSA.RefillCalculus

open Nom SepAlg Ref BaseStructure ResetSimulation AddressSimulation Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)

include he hi h1 h2 g hq in
/-- Every precise part supplies its own room. No primitive or
global availability hypothesis is needed. -/
theorem removal_absorbs :
    Der (extend Sg) E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) :=
  Proofs.removal_absorbs he hi h1 h2 g hq

variable {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

include he hi h1 h2 g hq in
/-- Repair of the base derivability claim for typed endpoints. The
conclusion is in the validated extension. All premises use the original
signature. No determinism or progress test on either loop is needed. -/
theorem fix_ignores
    (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hb' : Der Sg E (.lab .part (.prod K (inv P Q)) (hv Q (onBack Q t)) (inv P Q)))
    (hr : Der Sg E (.lab .part L (hv Q (.fix s t)) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der (extend Sg) E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.fix_ignores he hi h1 h2 g hq det hs ht hb hb' hr eq

end SSA.RefillCalculus
