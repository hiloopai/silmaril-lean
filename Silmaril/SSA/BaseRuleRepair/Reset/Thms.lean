module

public import Silmaril.SSA.BaseRuleRepair.Reset.Defs
import Silmaril.Proofs.SSA.BaseRuleRepair.Reset

/-!
# Weakening a reset without weakening the client

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.9 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Ref Nom BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR I Γ l}

variable {A : S.Ty} {P Q Q' : Assn I (A :: Γ)} {t : RTm I Γ l (.lab (.arr A))}

/-- Substitution of effects implies both unit identities. -/
theorem unit_grades (g : EffectSubst E) : UnitGrades E :=
  Proofs.unit_grades g

/-- Reset absorption using only weakening of two constant effects across
the two unit witnesses. -/
theorem absorb_entry_units (g : UnitGrades E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) :
    Der Sg E (.eqLab (inv P Q) (.slet (entry Q) (entry Q')) (entry Q) (inv P Q')) :=
  Proofs.absorb_entry_units g hq e

/-- §4.9 with exactly the three distinct §4.1 endpoint typings.
No typing of the client or its reset in a larger context is assumed. -/
theorem ignores_weaken_units (g : UnitGrades E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) (ht : Der Sg E (.lab .part L t (inv P Q)))
    (hvq : Der Sg E (.lab .part L (hv Q t) (inv P Q)))
    (hvq' : Der Sg E (.lab .part L (hv Q' t) (inv P Q')))
    (eq : Der Sg E (.eqLab L t (hv Q t) (inv P Q))) :
    Der Sg E (.eqLab L t (hv Q' t) (inv P Q')) :=
  Proofs.ignores_weaken_units g hq e ht hvq hvq' eq

/-- The larger reset absorbs the more restricted reset placed before it.
Both stoup and entry assertions may depend on the argument. -/
theorem absorb_entry (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) :
    Der Sg E (.eqLab (inv P Q) (.slet (entry Q) (entry Q')) (entry Q) (inv P Q')) :=
  Proofs.absorb_entry g hq e

/-- §4.9 with exactly the three distinct §4.1 endpoint typings.
No typing of the client or its reset in a larger context is assumed. -/
theorem ignores_weaken (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) (ht : Der Sg E (.lab .part L t (inv P Q)))
    (hvq : Der Sg E (.lab .part L (hv Q t) (inv P Q)))
    (hvq' : Der Sg E (.lab .part L (hv Q' t) (inv P Q')))
    (eq : Der Sg E (.eqLab L t (hv Q t) (inv P Q))) :
    Der Sg E (.eqLab L t (hv Q' t) (inv P Q')) :=
  Proofs.ignores_weaken g hq e ht hvq hvq' eq

end SSA.BaseRuleRepair
