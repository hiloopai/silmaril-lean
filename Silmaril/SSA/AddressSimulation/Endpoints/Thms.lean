module

public import Silmaril.SSA.AddressSimulation.Cut.Thms

import Silmaril.Proofs.SSA.AddressSimulation.Endpoints

/-! New M9 derivation for Neel Krishnaswami's λ_lab at typed endpoints.
Composition by stoup let avoids weakening the body and the handler.
See NOTICES/KrishnaswamiSSA and the comparison of theory §5.5. -/

public section

namespace SSA.AddressSimulation

section General

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)

variable {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

include g hq in
/-- Derive M9 given the partial typings of the displayed terms. There
are no rule restrictions on these derivations or on the equation. -/
theorem fix_endpoints
    (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (absorb : Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))
    (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hb' : Der Sg E (.lab .part (.prod K (inv P Q)) (hv Q (onBack Q t)) (inv P Q)))
    (hr : Der Sg E (.lab .part L (hv Q (.fix s t)) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.fix_endpoints g hq det absorb hs ht hb hb' hr eq

include g hq in
/-- With name-free arguments only one back-edge typing is needed.
The handler and body still admit all the base rules. -/
theorem fix_nameFree (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)
    (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (absorb : Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))
    (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.fix_nameFree g hq hA det absorb hs ht hb eq

end General

section Heap

open ResetSimulation Ref BaseStructure Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {P : Assn (model N) (A :: Γ)} (a : Tm sig .pure (A :: Γ) (.base .loc))
  {t : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
  {s : RTm (model N) Γ l (.lab k)}

/-- A mutable cell addressed by the loop argument. The body, handler
and endpoints may use all the rules of the validated heap theory. -/
theorem address_endpoints
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K))
    (ht : Der (baseSpecs N) (HeapTypicality.effects N)
      (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (hb : Der (baseSpecs N) (HeapTypicality.effects N)
      (.lab .part (.prod K (inv P (ptAny a))) (onBack (ptAny a) t) (inv P (ptAny a))))
    (hb' : Der (baseSpecs N) (HeapTypicality.effects N)
      (.lab .part (.prod K (inv P (ptAny a))) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a))))
    (hr : Der (baseSpecs N) (HeapTypicality.effects N)
      (.lab .part L (hv (ptAny a) (.fix s t)) (inv P (ptAny a))))
    (eq : Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) :=
  Proofs.address_endpoints a hs ht hb hb' hr eq

end Heap

end SSA.AddressSimulation
