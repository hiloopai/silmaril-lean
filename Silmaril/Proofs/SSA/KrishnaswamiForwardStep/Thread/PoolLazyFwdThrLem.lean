module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdThrLem.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrLem.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

theorem proof_fwdThr_quiet_base {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸}
    {B N : Finset 𝔸} (h : BStep M sem σ₂ s B N .quiet σ₂') (ho : σ₂'.out = FMap.empty) :
    ∃ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      σ₂.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p) := by
  cases h with
  | base hs _ _ _ _ _ _ => exact ⟨_, _, _, _, hs⟩
  | @ret x p hs =>
    exfalso
    have := congrArg (fun m => m.val s) ho
    simp [Cfg.putOut] at this

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem FwdAt.proof_restPool {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    (θ • r.2.2.1).pool = (bdPerm pre • x.pool).pool :=
  h.rest.pool

theorem FwdAt.proof_thr_not_start {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {s : 𝔸}
    {e : Tree (thrSigF 𝔸 Fml S).R Y × Part 𝔸 W Fml} (hs : r.2.2.1.pool.val s = some e) :
    ∀ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x ≠ LzSt.start S Y g x.env sn := by
  intro g sn hx
  have h1 : (θ • r.2.2.1).pool.val (θ s) = some (θ • e) := by
    rw [Cfg.smul_pool, FMap.smul_val, FinPerm.inv_apply_self, hs]
    rfl
  rw [FwdAt.proof_restPool h, hx, Cfg.smul_pool] at h1
  simp [LzSt.start, FMap.smul_val, FMap.empty] at h1

end

end SSA.V15c66f83.SC.Pool
