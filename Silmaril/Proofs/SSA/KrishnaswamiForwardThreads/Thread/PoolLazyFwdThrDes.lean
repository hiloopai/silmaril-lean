module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrDes.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDes.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.V96c4f21a.SC.Pool (FwdThrDestroyOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdThrDestroyOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hOut : FtyOutOk M sem E fz own G Rs F τz d Jr)
    (hBind : FtyBindOk M sem E fz own G Rs F τz d Jr) :
    FwdThrDestroyOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB htk hJ ho
    hkp ho'
  obtain ⟨ℓ, r, rfl⟩ := hP
  by_cases h1 : θ ℓ ∈ x.priv
  · exact fty_priv E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc h1 hat
      hfit hl hb hacc hMv hF hB htk hJ ho hkp ho'
  by_cases h2 : ∃ e, x.pool.lk.val (θ ℓ) = some e ∧ e.2.isHeld = false
  · exact fty_copy E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc
      ⟨h1, h2⟩ hat hfit hl hb hacc hMv hF hB htk hJ ho hkp ho'
  have h2' : ∀ e, x.pool.lk.val (θ ℓ) = some e → e.2.isHeld = true := fun e he => by
    cases h : e.2.isHeld
    · exact absurd ⟨e, he, h⟩ h2
    · rfl
  by_cases h3 : ∃ c ∈ pre, c.2 ∈ insert (θ ℓ) (supp (𝔸 := 𝔸) (θ • r))
  · exact hBind H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨h1, h2', h3⟩ hat hfit hl hb hacc
      hMv hF hB htk hJ ho hkp ho'
  · exact hOut H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc
      ⟨h1, h2', fun c hc h => h3 ⟨c, hc, h⟩⟩ hat hfit hl hb hacc hMv hF hB htk hJ ho hkp ho'

end

end SSA.V13afee2b.SC.Pool
