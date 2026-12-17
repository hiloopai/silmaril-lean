module

public import Silmaril.SSA.RunJudgments.Sequence.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix.Thms
public import Silmaril.SSA.RunJudgments.Iteration.Defs
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Nonblocking

/-! Adapt Neel Krishnaswami's composition laws to the typed tests.
The names post records the known part at each reentry. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- Model-wide sequencing specializes to the local typed law.
No extra premise is used at ro or nb. -/
theorem bind_model {π : Pred} (det : π = .det → SSA.SC.DetSeq T) : BindLaw T π :=
  Proofs.bind_model he hi hw hl det

theorem bind_nb : BindLaw T .nb :=
  Proofs.bind_nb he hi hw hl

/-- Krishnaswami's NbR.dagger on the invariant that records each part's support. -/
theorem iter_nb : IterLaw T .nb :=
  Proofs.iter_nb he hi hw hl

omit he hi hl in
/-- The analogous implication for the author's determinacy hypothesis. -/
theorem iter_det (law : SSA.SC.DetLoop T) : IterLaw T .det :=
  Proofs.iter_det hw law

end SSA.RunEffects.Judgment
