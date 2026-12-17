module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruAll.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/DetThruAll.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

@[expose] public section

universe u

namespace SSA.Vaa55df56

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The deterministic converse assuming nondivergence at fitting starts in environments
with a permutation action on their states. -/
def DetConvStart (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) : Prop :=
  ∀ {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml}, supp p ⊆ D → LeRet M sem D c c' p → V4b3f8f5b.SC.Pool.DetR M sem D c' p →
    (∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸)
      (o : Option Fml) (q : E.Q), D ⊆ D₁ → Start E D₁ T t p o q →
      Fits sem (Cfg.one T t c' p o) (E.part q) → ¬ (sys M sem E).Div (D₁, Cfg.one T t c' p o, q)) →
    LeRet M sem D c' c p

end SC.Pool
end SSA.Vaa55df56
