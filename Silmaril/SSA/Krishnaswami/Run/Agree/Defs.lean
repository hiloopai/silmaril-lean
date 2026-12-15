module

public import Silmaril.SSA.Krishnaswami.Run.Transport.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Agree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Agreement composes (lab-assertions-theory.md 3.7, (M4))

* `out_eq_iff`: two trees have the same `out` from a state exactly when both fault, or
  neither does and they have the same outcomes and the same divergence.
* `Triple.of_agree`: a triple is carried along agreement.
* `Agree.bind`, 3.7: if `c : S ⟶ 𝒬`, `c ≈ c'` on `S`, and `d x ≈ d' x` on `𝒬_x` for every `x`, then
  `c ; d ≈ c' ; d'` on `S`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- `o` is the outcome of a run of `c` from `w` that exits. -/
def ExitsTo (c : Tree S.R X) (w : W) (o : Res 𝔸 (X × W)) : Prop :=
  ∃ B x w', M.Exits c w B x w' ∧ o = Res.mk B (x, w')

end Machine

end SSA
