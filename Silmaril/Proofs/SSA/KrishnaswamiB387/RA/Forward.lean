module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Forward.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.CurStep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Forward.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

theorem RInv.proof_step_sub {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInv R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') {q : Mem} (hq : Sub q m)
    (hg : Sub (R.erase q) g.1) : Sub q m' := by
  obtain ⟨hR, hC⟩ := hI
  obtain ⟨τ, hF⟩ := hR.whole
  cases hs with
  | @base σs 𝒱 i k v κ _ _ _ b V' htr hact hB hB' =>
    obtain ⟨v₁, κ', p, hp, hv, rfl⟩ := hR.corr.node htr (fun h => nomatch h)
    obtain rfl : v = v₁ := hv.symm
    have hui := untid_tid hR.corr (St.mem_threads.2 ⟨_, htr⟩)
    obtain ⟨hne, e, he, hpe, -⟩ := can_base_parts hF hp (hR.safe _ _ _ hp)
    exact hC.base_sub hp hpe.1 hne (by rw [hui]; exact hact) hq
      (hg.trans (sub_env_of_others he))
  | _ => exact hq

end RAV

end SSA
