module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffRo.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffValid.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffRo.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSemD16 I} {l k : S.LTy}
  {L : LTyRD16 T.parts Γ l}

theorem CEffReg9BA.then_ {P : CAssnD16 T Γ} {r : CTm9BA T Γ ξ l .reg} {δ : Fx} (h : CEffReg9BA Es L r P δ)
    (φ : Fx) : CEffReg9BA Es (L.seq φ) r P (δ.both φ) := fun π hπ γ q hq D hD hqD =>
  (h π (Fx.has_both.1 hπ).1 γ q hq D hD hqD).then_ (Fx.has_both.1 hπ).2

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

omit hW1 in
/-- **(ro)**: the safety clause of `ro-inv` for a relation (notes/concurrent/safety.md 3.3).  It
is not a consequence of the laws: it uses the effect clause of the premise, which is read on the
SC machine. -/
def SafeRel.RoInv (R : SafeRel T) (Es : EffSemD16 I) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P F' F : CAssnD16 T Γ}
    {r : CTm9BA T Γ ξ l .reg} {δ : Fx}, R.ValidReg L r P → CEffReg9BA Es L r P δ → δ.ro → ∀ φ : Fx,
    R.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F)

end Ref

end SSA
