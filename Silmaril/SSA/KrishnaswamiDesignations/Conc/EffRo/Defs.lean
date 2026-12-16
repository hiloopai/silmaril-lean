module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffRo.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSem I}
  {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-! ### then -/

theorem _root_.SSA.Designated.SC.EffAt.then_ {π : Pred} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAt Es π L γ D c q) {φ : Fx} (hφ : φ.has π) :
    EffAt Es π (L.seq φ) γ D c q :=
  h.narrow (fun e => by rw [LTyR.at_seq]) fun e _ he => by
    rw [LTyR.fx_seq_apply]
    exact Fx.has_both.2 ⟨he, hφ⟩

theorem _root_.SSA.Designated.SC.CEffReg.then_ {P : CAssn T Γ} {r : CTm T Γ ξ l .reg} {δ : Fx}
    (h : CEffReg Es L r P δ)
    (φ : Fx) : CEffReg Es (L.seq φ) r P (δ.both φ) := fun π hπ γ q hq D hD hqD =>
  (h π (Fx.has_both.1 hπ).1 γ q hq D hD hqD).then_ (Fx.has_both.1 hπ).2

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

omit hW1 in
/-- **(ro)**: the safety clause of `ro-inv` for a relation (notes/concurrent/safety.md 3.3).  It
is not a consequence of the laws: it uses the effect clause of the premise, which is read on the
SC machine. -/
def SafeRel.RoInv (R : SafeRel T) (Es : EffSem I) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx}, R.ValidReg L r P → CEffReg Es L r P δ → δ.ro → ∀ φ : Fx,
    R.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F)

end Ref

end SSA.Designated
