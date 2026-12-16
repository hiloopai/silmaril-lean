module

public import Silmaril.SSA.AddressSimulation.Endpoints.Thms

import Silmaril.Proofs.SSA.AddressSimulation.Transport

/-! Derive M9 for arguments carrying names. Keep a stoup let in the
simulated body, so its typing can still cross binders after substitution.
New proofs on Neel Krishnaswami's pinned base calculus. -/

public section

namespace SSA.AddressSimulation

section General

open ResetSimulation Ref BaseStructure ResourceLaws Nom Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)

variable {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

include g hq in
/-- Derive M9 allowing arbitrary argument support. Only the two
original typings must avoid replacement and read-only inversion. -/
theorem fix_transport (f : FrameLaw E) (b : ThenLaws E) (rep : Represents E)
    (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (absorb : Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))
    (hs : On Sg E WithoutReplaceInv (.lab .part L s K))
    (ht : On Sg E WithoutReplaceInv (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.fix_transport g hq f b rep det absorb hs ht eq

end General

section Heap

open ResetSimulation Ref BaseStructure Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {P : Assn (model N) (A :: Γ)} (a : Tm sig .pure (A :: Γ) (.base .loc))
  {t : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
  {s : RTm (model N) Γ l (.lab k)}

/-- M9 in the validated heap calculus, including an address given
by the loop argument. The equation premise allows all base rules. -/
theorem fix_address
    (hs : On (baseSpecs N) (HeapTypicality.effects N) WithoutReplaceInv (.lab .part L s K))
    (ht : On (baseSpecs N) (HeapTypicality.effects N) WithoutReplaceInv
      (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (eq : Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) :=
  Proofs.fix_address a hs ht eq

/-- The same result with only the two restricted free schemas,
including the requirement that their tails type under the empty table. -/
theorem fix_address_free
    (hs : On (Cell.signature N) (HeapTypicality.effects N) WithoutReplaceInv (.lab .part L s K))
    (ht : On (Cell.signature N) (HeapTypicality.effects N) WithoutReplaceInv
      (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (eq : Der (Cell.signature N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (Cell.signature N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) :=
  Proofs.fix_address_free a hs ht eq

end Heap

end SSA.AddressSimulation
