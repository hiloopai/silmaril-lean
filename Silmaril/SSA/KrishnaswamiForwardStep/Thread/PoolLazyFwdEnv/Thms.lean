module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnv.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **If the lazy rest has no result, neither has the real rest** (`FwdAt.rest`, `BackPool.out`). -/
theorem FwdAt.restOut_none {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) (hx : x.pool.out = FMap.empty)
    (s : 𝔸) : r.2.2.1.out.val s = none :=
  FwdAt.proof_restOut_none hat hx s

/-- **The take of a result of the rest is excluded if the lazy rest has no result.** -/
theorem fwdEnvTake_empty {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hx : x.pool.out = FMap.empty)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False :=
  proof_fwdEnvTake_empty hat hx hm hq

/-- Before the result of the round is taken the lazy rest has no result. -/
theorem fwdEnvTake_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hs : ∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False :=
  proof_fwdEnvTake_start hat hs hm hq

/-- **The take of a result of the rest is excluded** (`FwdAt.restOut`: the real rest has no
result). -/
theorem fwdEnvTake {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False :=
  proof_fwdEnvTake hat hm hq

/-- **`FwdEnvEOk` from what is left of it** and `fwdEnv_E_quiet_start`. -/
theorem fwdEnvEOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hR : FwdEnvERestOk M sem E fz own G Rs F τz d Jr) :
    FwdEnvEOk M sem E fz own G Rs F τz d Jr :=
  proof_fwdEnvEOk_of E fz own G Rs F τz d Jr hR

/-- **`FwdMoveEnvOk` from its cases**: the take of a result of the rest is excluded (`fwdEnvTake`);
a step of an old thread is `FwdEnvOldOk`; a move of `E` beside the old threads is `FwdEnvEOk`. -/
theorem fwdMoveEnvOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hO : FwdEnvOldOk M sem E fz own G Rs F τz d Jr)
    (hE : FwdEnvERestOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveEnvOk M sem E fz own G Rs F τz d Jr :=
  proof_fwdMoveEnvOk_of E fz own G Rs F τz d Jr hO hE

end

end SSA.V15c66f83.SC.Pool
