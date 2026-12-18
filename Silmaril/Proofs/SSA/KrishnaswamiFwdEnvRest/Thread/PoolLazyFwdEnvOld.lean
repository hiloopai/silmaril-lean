module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOld.Defs
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldB.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvOld.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdEnvOldOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hMk : FwdEnvOldMakeOk M sem E fz own G Rs F τz d Jr)
    (hAf : FwdEnvOldAfterOk M sem E fz own G Rs F τz d Jr) :
    SSA.V0ec8184a.SC.Pool.FwdEnvOldOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq hlb hacc hMv hF hB hck hgv
    hJ ho hp ho'
  by_cases hfr : q'.2.2.free = q.2.2.free
  · by_cases hst : q.1.pool = FMap.empty
    · exact feo_start E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat
        hfit hl hm hq hlb hacc hMv hF hB hgv hst hfr
    · exact hAf H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq hlb hacc hMv hF hB
        hck hgv hJ ho hp ho' hst hfr
  · exact hMk H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq hlb hacc hMv hF hB
      hck hgv hJ ho hp ho' hfr

end SSA.Vf0941925.SC.Pool
