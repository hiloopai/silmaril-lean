module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrRel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrRel.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.V96c4f21a.SC.Pool (FwdThrReleaseOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdThrReleaseOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hCD : FtrCopyDirtyOk M sem E fz own G Rs F τz d Jr)
    (hOut : FtrOutOk M sem E fz own G Rs F τz d Jr)
    (hFl : FtrFlushOk M sem E fz own G Rs F τz d Jr)
    (hPT : FtrPrivTkOk M sem E fz own G Rs F τz d Jr) :
    FwdThrReleaseOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB _ hJ ho hkp
    ho'
  obtain ⟨ℓ, r, rfl⟩ := hP
  have hOwn := ftr_own_ok (M := M) (sem := sem) E fz own G Rs F τz d Jr
  by_cases hp : ftrN θ pre ℓ ∈ x.priv
  · exact hOwn H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc (Or.inl hp) hat hfit hl hb hacc hMv
      hF hB hJ ho hkp ho'
  by_cases hd : FtrDirty x (ftrN θ pre ℓ) (ftrPart θ pre r)
  · by_cases hn : x.pool.lk.val (ftrN θ pre ℓ) = none
    · exact hOwn H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc (Or.inr ⟨hp, hn, hd⟩) hat hfit hl
        hb hacc hMv hF hB hJ ho hkp ho'
    · exact hCD H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hp, hn, hd⟩ hat hfit hl hb hacc
        hMv hF hB hJ ho hkp ho'
  by_cases ht : Disjoint (tkn (ftrPart θ pre r)) x.priv
  · by_cases hn : x.pool.lk.val (ftrN θ pre ℓ) = none
    · exact hOut H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hp, hn, hd, ht⟩ hat hfit hl hb
        hacc hMv hF hB hJ ho hkp ho'
    · exact hFl H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hp, hn, hd, ht⟩ hat hfit hl hb
        hacc hMv hF hB hJ ho hkp ho'
  · exact hPT H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hp, hd, ht⟩ hat hfit hl hb hacc hMv
      hF hB hJ ho hkp ho'

end

end SSA.V13afee2b.SC.Pool
