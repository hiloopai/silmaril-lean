module

public import Silmaril.SSA.RunEffectSound.Defs
public import Silmaril.SSA.RunCong.Interface.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.JudgSemRuns.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.SoundOrder.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Author

/-! The exact typing clauses of Neel Krishnaswami's JudgSemRuns
and SoundOrder in the simultaneous interpretation. -/

public section

namespace SSA.RunEffects.Judgment

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {j : CJudg T 𝓔}

/-- At typings the simultaneous interpretation agrees in both directions
with the author's safety on runs and the new effect clause. -/
theorem author_iff (ty : j.IsTy) : Meaning j ↔ j.SafeRuns ∧ j.EffR :=
  Proofs.author_iff ty

/-- Also obtain validity of both endpoints of any equation. The converse
there would omit the required comparison of the two denotations. -/
theorem author (h : Meaning j) : j.SafeRuns ∧ j.EffR :=
  Proofs.author h

end SSA.RunEffects.Judgment
