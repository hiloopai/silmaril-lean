module

public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdThrJoinA.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrJoinA.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftj_of_cases {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hA : FtjPrivOk M sem E fz own G Rs F τz d Jr) (hB : FtjCopyOk M sem E fz own G Rs F τz d Jr)
    (hC : FtjOutOk M sem E fz own G Rs F τz d Jr) (hD : FtjBindOk M sem E fz own G Rs F τz d Jr) :
    FwdThrJoinOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB' htk hstv hJ
    ho hkp ho'
  obtain ⟨a, pq, rfl⟩ := hP
  cases hl
  by_cases h1 : x.pool.th.val ((bdPerm pre)⁻¹ (θ a)) = none
  · by_cases h2 : ∃ b ∈ pre, b.2 ∈ supp (𝔸 := 𝔸) (θ • pq)
    · exact hD H θ pre gh x D σr σr' q q' B N a pq z l acc ⟨h1, h2⟩ hat hfit hb hacc hMv hF hB'
        htk hstv hJ ho hkp ho'
    · exact hC H θ pre gh x D σr σr' q q' B N a pq z l acc
        ⟨h1, fun b hb hm => h2 ⟨b, hb, hm⟩⟩ hat hfit hb hacc hMv hF hB' htk hstv hJ ho hkp ho'
  · by_cases h2 : (bdPerm pre)⁻¹ (θ a) ∈ x.priv
    · exact hA H θ pre gh x D σr σr' q q' B N a pq z l acc ⟨h1, h2⟩ hat hfit hb hacc hMv hF hB'
        htk hstv hJ ho hkp ho'
    · exact hB H θ pre gh x D σr σr' q q' B N a pq z l acc ⟨h1, h2⟩ hat hfit hb hacc hMv hF hB'
        htk hstv hJ ho hkp ho'

end

end SSA.Vf590ad4c.SC.Pool
