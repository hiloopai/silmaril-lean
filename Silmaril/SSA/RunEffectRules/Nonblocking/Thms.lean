module

public import Silmaril.SSA.RunJudgments.Sequence.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Stop.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Nonblocking

/-! Specialize Neel Krishnaswami's 94785256 nonblocking theorem to a
typed continuation and to the stop of a child. -/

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

/-- Recording the returned part's support discharges the continuation test. -/
theorem bind_nb : BindLaw T .nb :=
  Proofs.bind_nb he hi hw hl

/-- Route all returns to a principal stop with a specified deposit.
The original tree cannot stop as principal. Surviving children are allowed. -/
theorem bind_stop {X Y : Type} [Nominal A X] [Nominal A Y]
    {D : Finset A} {p : Part A W T.Fml} {Q : Set (Part A W T.Fml)} {c : T.Tr X}
    (v : Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 ∈ Q}) (fun _ => ∅) D c p)
    (nb : Reserved.NbR I.Mt T.sem (fun _ => ∅) D c p) :
    Pool.ValidRuns I.Mt T.sem (fun _ => ∅) (fun _ => Q) D (c.bind fun _ => (Tree.stopT : T.Tr Y)) p ∧
      Reserved.NbR I.Mt T.sem (fun _ => Q) D (c.bind fun _ => (Tree.stopT : T.Tr Y)) p :=
  Proofs.bind_stop he hi hw hl v nb

end SSA.RunEffects.Judgment
