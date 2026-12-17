module

public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.DetThruAll.Defs
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruAll.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.DetThruOrder.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/DetThruAll.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

universe u

namespace SSA.Vaa55df56.Proofs

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open SSA.Vaa55df56.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem detConvStart (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)) :
    DetConvStart M sem := by
  intro X _ D c c' p _ hle hdet hnd
  exact Vaa55df56.SC.Pool.DetThru.conv hW hE hsem hle
    (Vb0560279.SC.Pool.DetR.thru hW hE hI hL hnb hsem hle.valid'.sup hdet)
    (V4b3f8f5b.SC.Pool.DetR.nbR hW (fun a => (hL a).persAct) hE hI hsem hnb hle.valid'.sup hdet) hnd

end SC.Pool
end SSA.Vaa55df56.Proofs
