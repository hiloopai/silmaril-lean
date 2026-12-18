module

public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Inv.lean
   Revision 96c4f21acce798cf04d904aef15fc5d696b0917c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V96c4f21a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk)
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)
open _root_.SSA.SC.Pool (Rd Colours Rounds)
open _root_.SSA.V79f482db.SC.Pool (sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool
open scoped Pointwise ProdAlg

section Keep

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

end Keep

end SSA.V96c4f21a.SC.Pool
