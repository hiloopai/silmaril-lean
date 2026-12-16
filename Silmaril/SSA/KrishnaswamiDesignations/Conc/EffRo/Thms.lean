module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffRo.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EffRo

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

theorem _root_.SSA.Designated.SC.CEffLab.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLab Es L t M)
    (φ : Fx) : CEffLab Es (L.seq φ) t (M.seq φ) :=
  _root_.SSA.Designated.SC.CEffLab.proof_then_ h φ

/-! ### ro-inv -/

/-- The ends of a read-only region: each is an exit of the stoup, at a label whose effect has
`ro`, with the part of the entry. -/
theorem _root_.SSA.Designated.SC.EffAt.ro_ends {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml}
    (h : EffAt Es .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.EndsIn (fun _ => {y : I.lab l × W |
      (y.1, ((y.2, q.1.2) : Part 𝔸 W T.Fml)) ∈ postE L γ q.2 .ro ∧ y.2 = q.1.1}) D c q.1.1 :=
  _root_.SSA.Designated.SC.EffAt.proof_ro_ends h hqD

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- ro-inv, the safety clause in the partial mode. -/
theorem scPart_roInv : (scPart T).RoInv Es :=
  proof_scPart_roInv hW1

/-- ro-inv, the safety clause in the total mode. -/
theorem scTot_roInv : (scTot T).RoInv Es :=
  proof_scTot_roInv hW1

/-- ro-inv, the effect clause. -/
theorem _root_.SSA.Designated.SC.CEffReg.roInv (hLoc : ∀ a, I.mach.LocalAct a) {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : CEffReg Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CEffReg Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  _root_.SSA.Designated.SC.CEffReg.proof_roInv hW1 hLoc he hro φ

end Ref

end SSA.Designated
