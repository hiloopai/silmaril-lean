module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruOrder.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/DetThruOrder.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

universe u

namespace SSA.Vaa55df56.Proofs

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool.DetThru

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem conv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hle : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (hnb : NbR M sem (fun _ => ∅) D c' p)
    (hnd : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸)
      (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) (q : E.Q), D ⊆ D₁ → Start E D₁ T t p o q →
      Fits sem (Cfg.one T t c' p o) (E.part q) → ¬ (sys M sem E).Div (D₁, Cfg.one T t c' p o, q)) :
    LeRet M sem D c' c p := by
  refine ⟨hle.valid', hle.valid, showsLeS_iff.2 fun E _ D₁ q t T o hD hK _ hF' => ?_,
    fun E _ D₁ q t T o hD hK hS hF' q' hs =>
      (nbR_iff.1 hnb E D₁ q t T o hD hK hS hF' q' hs).elim⟩
  have hF : Fits sem (Cfg.one T t c p o) (E.part q) := fits_one_iff.1 hF'
  have hKc : Known E D₁ (Cfg.one T t c p o) q :=
    hK.known (hle.valid.sup.mono (Finset.coe_subset.2 hD))
  have hKc' : Known E D₁ (Cfg.one T t c' p o) q :=
    hK.known (hle.valid'.sup.mono (Finset.coe_subset.2 hD))
  have hndc : ¬ (sys M sem E).Div (D₁, Cfg.one T t c p o, q) := fun hd =>
    hnd E D₁ T t o q hD hK (fits_one_iff.1 hF') (LeRet.div_start hle hD hK hF hd)
  have hnbc : ∀ q', ¬ StuckAt M sem E.noMv D₁ (Cfg.one T t c p o) q q' := fun q' hs =>
    nbR_iff.1 hnb E.noMv D₁ q t T o hD hK.noMv (stopOk_empty o) hF' q'
      (hle.stuck E.noMv D₁ q t T o hD hK.noMv (stopOk_empty o) hF q' hs)
  obtain ⟨Dc, σf, hr, he⟩ := exists_end_of_not_div hnbc hndc
  obtain ⟨D'', hr'⟩ := LeRet.sreach_end hle hD hK hF hr he
  obtain ⟨z, r, rfl⟩ := DetThru.done_of_end h hD hK hF' hr' he
  have h2 := (h E D₁ q t T o hD hK hF').2 D'' z r hr'
  exact ShLeB387.poolLe hE hsem (ShLeB387.of_reach hr.reach
    (ShLe.names hW hE hsem h2 (Known.reach hW hr'.reach hKc') (names_of_reach hr'.reach) Dc)) hKc

end SC.Pool.DetThru
end SSA.Vaa55df56.Proofs
