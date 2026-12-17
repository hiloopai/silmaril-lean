module

public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdKey.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackAux.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdEnvLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdKey

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdKey.lean
   Revision 96c4f21acce798cf04d904aef15fc5d696b0917c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V96c4f21a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The entries of the lazy pool, from the clause `keyFree`. -/
theorem fwdk_tbl_of {a b c d e f h A : Finset 𝔸} (h0 : Disjoint (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ h) A) :
    Disjoint (c ∪ d) A :=
  proof_fwdk_tbl_of h0

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

/-- **The stand-ins of the liberal environment that are not made are known on the lazy side.** -/
theorem FwdAt.free_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) : x.env.free ⊆ l.1 :=
  FwdAt.proof_free_known hat

/-- **The part of the liberal environment has no token at a name that the lazy side does not know**:
the clause `privTk` after `priv` grows by fresh names. -/
theorem FwdAt.privTk_fresh {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {B : Finset 𝔸} (hB : Disjoint B l.1) :
    Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) (x.priv ∪ B) :=
  FwdAt.proof_privTk_fresh hat hB

end SSA.V96c4f21a.SC.Pool
