module

public import Silmaril.SSA.RunJudgments.Transfer.Thms
public import Silmaril.SSA.RunCong.Holed.Thms

/-! T4 in programs of Neel Krishnaswami's hole grammar typed on runs.
The post and exit tags belong to the surrounding program. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ Δ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {D : Finset A}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- No principal stops. Transfer the **whole program's** checked effect at
any outer stoup, including its destination tags. -/
theorem context_iff (eq : PoolRelRuns.Reg L r r' P)
    {Φ : Pool.Fill A I.sig T.Fml (regHoles I Γ l) → T.Tr (I.lab k)}
    {Q : Finset A → Set (I.lab k × Part A W T.Fml)} {q : LPart A W T.Fml}
    (h : Pool.HoledRuns I.Mt T.sem (regTy L P) Φ Q (fun _ => ∅) D q.1)
    (K : LTyR T.parts Δ k) (π : Pred) :
    Reserved.EffAtR π K D (Φ (regFill r)) q ↔ Reserved.EffAtR π K D (Φ (regFill r')) q :=
  let e := (eq.holed_runs hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw) h).equiv
  ⟨Reserved.EffAtR.lower hw e.2, Reserved.EffAtR.lower hw e.1⟩

/-- When the surrounding principal can stop, nonblocking transfers at that
specific post. This also covers a context used as a child. -/
theorem context_nb_iff (eq : PoolRelRuns.Reg L r r' P) {X : Type} [Nominal A X]
    {Φ : Pool.Fill A I.sig T.Fml (regHoles I Γ l) → T.Tr X}
    {Q : Finset A → Set (X × Part A W T.Fml)} {Sp : Finset A → Set (Part A W T.Fml)}
    {p : Part A W T.Fml} (h : Pool.HoledRuns I.Mt T.sem (regTy L P) Φ Q Sp D p) :
    Reserved.NbR I.Mt T.sem Sp D (Φ (regFill r)) p ↔ Reserved.NbR I.Mt T.sem Sp D (Φ (regFill r')) p :=
  let e := (eq.holed_runs hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw) h).equiv
  ⟨Reserved.NbR.lower e.2, Reserved.NbR.lower e.1⟩

end SSA.RunEffects.Judgment
