module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Inv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Inv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Inv.lean
   Revision cf4d43945702a529c117269f94400e52b738a116. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vcf4d4394.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd Colours RStart Rounds)
open _root_.SSA.Ve2a996fe.SC.Pool (LzSt BkGh tkn SafeActs Env.lazyOf PreStart)
open _root_.SSA.Vc314fd3e.SC.Pool (FwdHyp PEHyp RoundPool sdSys Env.goOn Env.tight_move)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk sdDark CopyKept Env.roundEnv)
open _root_.SSA.V0ec8184a.SC.Pool (FwdAt FwdStepOk fwdStartOk FwdMoveOk FwdRunOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The hypotheses of (S3) hold at the environment of a round**, with the least relation of the
results that go on. -/
theorem FwdHyp.round {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) :
    FwdHyp M sem (Env.roundEnv M sem E F) fz own G (resLeast G τz d Jr) (roundF M sem E F)
      τz d Jr :=
  FwdHyp.proof_round H

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

/-- **(S3) on runs, with (S4) in it, from what is to be shown of (S4)**: the relation is the relation
of (S3) with the invariant of (S4). -/
theorem fwdRunOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Y ⊕ A' → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hK : S4KeepOk M sem E fz own G Rs F Jr J J' sd c c' τ) :
    FwdRunOk M sem E fz own G Rs F Jr J J' sd c c' τ :=
  proof_fwdRunOk_of hK

end

end SSA.Vcf4d4394.SC.Pool
