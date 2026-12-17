module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERest.Defs
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERestA.Thms
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERestB.Thms
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvERestC.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvERest.lean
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

theorem proof_fwdEnvERestOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hQ : FeeAfterQuietOk M sem E fz own G Rs F τz d Jr)
    (hN : FeeAfterNodeOk M sem E fz own G Rs F τz d Jr) :
    SSA.V0ec8184a.SC.Pool.FwdEnvERestOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq hbs hfree hpriv hMv hF hB
    hck hgv hJ ho _hp ho' _hc
  by_cases hs : q.1.pool = FMap.empty
  · exact fee_start E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit
      hl hm hbs hfree hpriv hMv hF hB hgv hs
  · cases hl with
    | quiet =>
      by_cases hk : q'.2.2.prod = q.2.2.prod
      · exact fee_after_keep E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N .quiet z l
          acc hat hfit LRel.quiet hm hbs hfree hpriv hk hMv hF hB hs
      · exact hQ H θ pre gh x D σr σr' q q' B N z l acc hat hfit hm hq hbs hfree hpriv hk hMv hF
          hB hck hJ ho ho' hs
    | node lab =>
      exact hN H θ pre gh x D σr σr' q q' B N lab z l acc hat hfit hm hq hbs hfree hpriv hMv hF
        hB hck hgv hJ ho ho' hs
    | cont _ _ _ hx => exact hx.elim

end SSA.Vf0941925.SC.Pool
