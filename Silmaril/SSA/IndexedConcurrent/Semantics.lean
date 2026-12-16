module

public import Silmaril.SSA.IndexedConcurrent.Retract

/-!
# Nominal tree semantics of indexed annotated control

The interpretations are Neel Krishnaswami's original trees, including
the interleaving scheduler of `par` and the annotated nodes of `fork`
and `newlock`. No observation or erasure is applied.
-/

@[expose] public section

namespace SSA.Indexed

open Ref
open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

namespace RControl

variable {Γ : Ctx S} {l : S.LTy} {p : S.CTy}

noncomputable def den (t : RControl d I Γ l p) : I.env Γ → Ref.Sem I l p :=
  t.expand.den

@[simp] theorem den_quote (d : Dialect) (t : RTm I Γ l p) : (quote d t).den = t.den := by
  rw [den, expand_quote]

theorem den_smul (π : FinPerm 𝔸) (t : RControl d I Γ l p) (γ : I.env Γ) :
    RTm.SemRel I π l p (t.den γ) (t.den (π • γ)) :=
  RTm.den_smul π t.expand γ

end RControl

namespace CControl

variable {Γ : Ctx S} {l : S.LTy} {p : S.CTy}

noncomputable def den (t : CControl d T Γ l p) : I.env Γ → Ref.CSem T l p :=
  t.expand.den

@[simp] theorem den_quote (d : Dialect) (t : CTm T Γ l p) : (quote d t).den = t.den := by
  rw [den, expand_quote]

theorem den_smul (π : FinPerm 𝔸) (t : CControl d T Γ l p) (γ : I.env Γ) :
    CTm.CSemRel T π l p (t.den γ) (t.den (π • γ)) :=
  CTm.den_smul π t.expand γ

end CControl

end SSA.Indexed
