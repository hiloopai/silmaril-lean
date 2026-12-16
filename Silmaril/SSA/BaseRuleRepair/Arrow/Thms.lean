module

public import Silmaril.SSA.RuleCorrespondence.Control
import Silmaril.Proofs.SSA.BaseRuleRepair.Arrow

/-!
# Arrow extensionality with typed pointwise equations

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.5, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Ref Nom BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR I Γ l}

variable {m : Mode} {A : S.Ty} {Q : Assn I (A :: Γ)} {φ ψ : Fx}
  {t u : RTm I Γ l (.lab (.arr A))} {ε δ : E.E (A :: Γ)}

/-- From the jump typing, η expansion recovers even the original label grade.
Only the jump needs the requested mode. -/
theorem eta (ht : Der Sg E (.lab .part L t (.arr A Q φ)))
    (jump : Der Sg E (.reg m L.wk (.app t.wk (.var .z)) Q ε)) :
    Der Sg E (.lab m L (.lam (.app t.wk (.var .z))) (.arr A Q φ)) ∧
    Der Sg E (.eqLab L (.lam (.app t.wk (.var .z))) t (.arr A Q φ)) :=
  Proofs.eta ht jump

/-- The four typings are §4.1 endpoints of the premise and conclusion.
The jumps can have different effects. Nothing is weakened across a binder. -/
theorem arrow_ext (ht : Der Sg E (.lab .part L t (.arr A Q φ)))
    (hu : Der Sg E (.lab .part L u (.arr A Q ψ)))
    (jt : Der Sg E (.reg .part L.wk (.app t.wk (.var .z)) Q ε))
    (ju : Der Sg E (.reg .part L.wk (.app u.wk (.var .z)) Q δ))
    (eq : Der Sg E (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) Q)) :
    Der Sg E (.eqLab L t u (.arr A Q φ)) :=
  Proofs.arrow_ext ht hu jt ju eq

end SSA.BaseRuleRepair
