module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalSound.Thread.DetThruOrder

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/DetThruOrder.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

universe u

namespace SSA.Vaa55df56

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool.DetThru

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- Reverse the order using nondivergence only at starts that fit the right-hand pool. -/
theorem conv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hle : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (hnb : NbR M sem (fun _ => ∅) D c' p)
    (hnd : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (T : Tbl 𝔸 W Fml)
      (t : 𝔸) (o : Option Fml) (q : E.Q), D ⊆ D₁ → Start E D₁ T t p o q →
      Fits sem (Cfg.one T t c' p o) (E.part q) → ¬ (sys M sem E).Div (D₁, Cfg.one T t c' p o, q)) :
    LeRet M sem D c' c p :=
  Proofs.SC.Pool.DetThru.conv hW hE hsem hle h hnb hnd

end SC.Pool.DetThru
end SSA.Vaa55df56
