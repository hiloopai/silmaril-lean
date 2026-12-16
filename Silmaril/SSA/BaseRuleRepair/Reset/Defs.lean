module

public import Silmaril.SSA.RuleCorrespondence.Reset

/-!
# Weakening a reset without weakening the client

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.9 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BaseRuleRepair

open Ref Nom BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR I Γ l}

variable {A : S.Ty} {P Q Q' : Assn I (A :: Γ)} {t : RTm I Γ l (.lab (.arr A))}

/-- Two closed effects used by the canonical reset. Weakening twice by
unit (the exhale and inhale witnesses) leaves each expression unchanged. -/
structure UnitGrades (E : EffAlg I) : Prop where
  inhale {Δ : Ctx S} :
    E.wk (A := .unit) (E.wk (A := .unit) (E.inhale (Γ := Δ))) = E.inhale
  refill {Δ : Ctx S} :
    E.wk (A := .unit) (E.wk (A := .unit) (E.seq (Γ := Δ) E.exhale (E.seq E.inhale E.inhale))) =
      E.seq E.exhale (E.seq E.inhale E.inhale)

end SSA.BaseRuleRepair
