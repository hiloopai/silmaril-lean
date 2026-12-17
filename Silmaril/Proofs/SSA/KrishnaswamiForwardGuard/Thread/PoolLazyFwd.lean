module

public import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyFwd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwd.lean
   Revision 77bedd6d476ff1e4d0703cf224f424498ba00d88. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V77bedd6d.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.Vc44d1a9d.SC.Pool (FwdAt FwdMoveTo FwdStepOk FwdMoveThrOk FwdMoveContOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdMoveOk_of {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hE : FwdMoveEnvOk M sem E fz own G Rs F τz d Jr)
    (hT : FwdMoveThrOk M sem E fz own G Rs F τz d Jr)
    (hC : FwdMoveContOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb z l acc hat hfit hmv hMv hF hB hck htk hJ ho hp ho'
  rcases hmv with ⟨hrs, hacc⟩ | ⟨l₀, hl, henv⟩
  · cases hrs with
    | thr hl hb =>
      exact hT H θ pre gh x D σr σr' q q' B N lb _ z l acc hat hfit hl hb hacc hMv hF hB
        (fun lz => htk lz (RsThr.thr hl hb)) hJ ho hp ho'
    | resume h1 h2 h3 =>
      exact hC H θ pre gh x D σr σr' _ _ ∅ ∅ _ _ _ _ z l acc hat hfit (RsThr.resume h1 h2 h3)
        hacc hMv hF hB (fun lz => htk lz (RsThr.resume h1 h2 h3)) hJ ho hp ho'
  · exact hE H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl henv hMv hF hB
      (hck l₀ hl henv).1 (hck l₀ hl henv).2 hJ ho hp ho'

end

end SSA.V77bedd6d.SC.Pool
