module

public import Silmaril.SSA.KrishnaswamiB387.RA.Can.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Can.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_pool_mono_of_stays {σ' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hs : s ∈ σ'.pool.dom) : σ.pool.dom ⊆ σ'.pool.dom := by
  cases h <;> first
    | (exfalso
       revert hs
       simp [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest, Cfg.dropTok,
         FMap.dom_erase]
       done)
    | (intro b hb
       simp only [Cfg.setThr, Cfg.withTbl, Cfg.setTok, FMap.dom_insert, Finset.mem_insert]
       tauto)

end Pool

end SSA
