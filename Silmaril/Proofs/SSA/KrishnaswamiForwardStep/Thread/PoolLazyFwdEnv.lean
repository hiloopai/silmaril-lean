module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnv.Defs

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

theorem FwdAt.proof_restOut_none {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) (hx : x.pool.out = FMap.empty)
    (s : 𝔸) : r.2.2.1.out.val s = none := by
  have h1 := hat.rest.out
  rw [Cfg.smul_out, Cfg.smul_out, hx, FMap.smul_empty] at h1
  cases hv : r.2.2.1.out.val s with
  | none => rfl
  | some v =>
    have h2 := FMap.smul_val_of_some θ hv
    rw [h1, FMap.val_empty] at h2
    exact absurd h2 (by simp)

theorem proof_fwdEnvTake_empty {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hx : x.pool.out = FMap.empty)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False := by
  obtain ⟨ρ, g, o⟩ := q
  cases hm with
  | env _ _ _ _ => exact hq rfl
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    have h := FwdAt.proof_restOut_none hat hx s
    simp only at h
    rw [hout] at h
    exact absurd h (by simp)

theorem proof_fwdEnvTake_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hs : ∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False := by
  obtain ⟨g, sn, hx⟩ := hs
  refine proof_fwdEnvTake_empty hat ?_ hm hq
  rw [hx]
  rfl

theorem proof_fwdEnvTake {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hm : BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q') (hq : q'.1 ≠ q.1) : False := by
  have hro := hat.restOut
  obtain ⟨ρ, g, o⟩ := q
  cases hm with
  | env _ _ _ _ => exact hq rfl
  | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
    simp only at hro
    rw [hro, FMap.val_empty] at hout
    exact absurd hout (by simp)

theorem proof_fwdEnvEOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hR : FwdEnvERestOk M sem E fz own G Rs F τz d Jr) :
    FwdEnvEOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq hbs hfree hpriv hMv hF hB
    hck hgv hJ ho hp ho'
  by_cases hc : l₀ = .quiet ∧ q.1.pool = FMap.empty ∧ q'.2.2.pool = q.2.2.pool
  · obtain ⟨rfl, h1, h2⟩ := hc
    exact fwdEnv_E_quiet_start E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb z l acc
      hat hfit hl hm hq hbs hfree hpriv h2 hMv hF hB h1
  · exact hR H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq hbs hfree hpriv hMv hF
      hB hck hgv hJ ho hp ho' hc

theorem proof_fwdMoveEnvOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hO : FwdEnvOldOk M sem E fz own G Rs F τz d Jr)
    (hE : FwdEnvERestOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveEnvOk M sem E fz own G Rs F τz d Jr := by
  have hE := proof_fwdEnvEOk_of E fz own G Rs F τz d Jr hE
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hMv hF hB hck hgv hJ ho hp ho'
  by_cases hq : q'.1 = q.1
  · have hm' := hm
    obtain ⟨ρ, g, o⟩ := q
    obtain ⟨ρ', g', o'⟩ := q'
    cases hm' with
    | env hlib _ _ _ =>
      rcases hlib with ⟨hthr, hacc⟩ | ⟨hbs, hfree, hpriv⟩
      · exact hO H θ pre gh x D σr σr' _ _ B N lb l₀ z l acc hat hfit hl hm hq hthr hacc hMv
          hF hB hck hgv hJ ho hp ho'
      · exact hE H θ pre gh x D σr σr' _ _ B N lb l₀ z l acc hat hfit hl hm hq hbs hfree hpriv
          hMv hF hB hck hgv hJ ho hp ho'
    | @take _ _ _ _ _ _ _ s _ _ _ _ hout _ _ _ =>
      have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml Y => σ.out.val s) hq
      simp only [Cfg.dropTok, Cfg.dropOut, FMap.val_erase_self, hout] at h1
      exact absurd h1 (by simp)
  · exact (proof_fwdEnvTake hat hm hq).elim

end

end SSA.V15c66f83.SC.Pool
