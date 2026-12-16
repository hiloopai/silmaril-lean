module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyRel.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Typed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRel.lean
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
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]

/-- RA-safety in the partial mode, for any postcondition of the calculus: `RSafeAt R L γ D V c q`
is `RSafeP R (L.at γ) D V c q`. -/
def RSafeP (R : RAV.Over I.Mt Mem) {T : ThrModel I.toInterpretation 𝒩} {l : S.LTy} (Post : PostL T l) (D : Finset 𝔸) (V : RA.View 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 Mem T.Fml) : Prop :=
  RAV.RSafeD R.MR (R.semUp T.sem) (R.upQ fun _ => postP Post q.2)
    (R.upS fun _ => (∅ : Set (Part 𝔸 W T.Fml))) D V c q.1

/-- **The safety relation of RA in the partial mode**: a holding is a view and an RA part of the
calculus. -/
noncomputable def raPart (R : RAV.Over I.Mt Mem) (T : ThrModel I.toInterpretation 𝒩) :
    SafeRel T where
  Rs := RA.View 𝔸 × LPart 𝔸 Mem T.Fml
  er ρ := eraseL R ρ.2
  Kn D ρ := R.Cur ρ.1 ρ.2.1.1 ∧ supp (𝔸 := 𝔸) ρ.1 ⊆ D ∧ supp (𝔸 := 𝔸) ρ.2.1 ⊆ D
  safe Post D c ρ := RSafeP R Post D ρ.1 c ρ.2

variable {R : RAV.Over I.Mt Mem} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- Validity of a region in the relation is its RA validity. -/
theorem raPart_validReg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    (raPart R T).ValidReg L r P ↔ RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) :=
  ⟨fun h γ D hD V q hq hc hV hqD => h γ (V, q) hq D hD ⟨hc, hV, hqD⟩,
    fun h γ ρ hρ D hD hK => h γ D hD ρ.1 ρ.2 hρ hK.1 hK.2.1 hK.2.2⟩

/-- Validity of a term with an exit in the relation is its RA validity. -/
theorem raPart_validLab {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    (raPart R T).ValidLab L t M ↔
      RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) :=
  ⟨fun h γ e D hD V q hq hc hV hqD => h γ e (V, q) hq D hD ⟨hc, hV, hqD⟩,
    fun h γ e ρ hρ D hD hK => h γ e D hD ρ.1 ρ.2 hρ hK.1 hK.2.1 hK.2.2⟩

/-! ## The laws that need no more than RA-safety has -/

theorem raPart_knMono : (raPart R T).KnMono := fun h hK => ⟨hK.1, hK.2.1.trans h, hK.2.2.trans h⟩

end Ref

end SSA.Designated
