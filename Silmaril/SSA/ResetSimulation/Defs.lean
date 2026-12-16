module

public import Silmaril.SSA.ResourceLaws.Loop.Thms

/-!
# Moving the loop header between exhale and inhale

New M9 derivations in Neel Krishnaswami's λ_lab, base §4.9 and theory §5.5.
See [the source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

namespace SSA.ResetSimulation

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode} {P Q : Assn I (A :: Γ)}

/-- The intermediate invariant owns only the remainder. -/
def rest (P : Assn I (A :: Γ)) : LTyR I Γ (.arr A) := .arr A P .none

/-- Keep the argument and remove the precise part before jumping. -/
def remove (Q : Assn I (A :: Γ)) (u : RTm I Γ l (.lab (.arr A))) :
    RTm I Γ l (.lab (.arr A)) :=
  .lam (.exhale .unit Q.wk (RTm.app u.wk (.var .z)).wk)

/-- Refill before jumping. This label needs only a partial typing. -/
def refill (Q : Assn I (A :: Γ)) (u : RTm I Γ l (.lab (.arr A))) :
    RTm I Γ l (.lab (.arr A)) :=
  .lam (.inhale .unit Q.wk (RTm.app u.wk (.var .z)).wk)

/-- Leave ordinary exits alone. Remove Q at the argument of a recursive exit. -/
def back (Q : Assn I (A :: Γ)) : RTm I Γ (.prod k (.arr A)) (.lab (.prod k (.arr A))) :=
  .pair (.fst .stoup) (remove Q (.snd .stoup))

/-- Shift the recursive entry point to the remainder. -/
def shifted (Q : Assn I (A :: Γ)) (t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))) :
    RTm I Γ (.prod k (.arr A)) (.lab (.arr A)) :=
  refill Q (t.ssubst (back Q))

end SSA.ResetSimulation
