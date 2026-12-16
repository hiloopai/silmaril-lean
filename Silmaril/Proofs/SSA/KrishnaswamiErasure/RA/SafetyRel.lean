module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyRel.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Typed.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyX.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRel.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]

variable {R : RAV.Over I.Mt Mem} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem proof_raPart_eq_xPart : raPart R T = xPart R.toErasure R.MR T (fun _ => none) := by
  have h : @(fun {l : S.LTy} (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l))
        (ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml) => RSafeP R Post D ρ.1 c ρ.2) =
      @(fun {l : S.LTy} (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l))
        (ρ : RA.View 𝔸 × LPart 𝔸 Mem T.Fml) =>
          RSafeXP R.toErasure R.MR (fun _ => none) Post D ρ.1 c ρ.2) := by
    funext l Post D c ρ
    exact propext RAV.rSafeX_none_iff.symm
  unfold raPart xPart
  exact congrArg (fun s : {l : S.LTy} → PostL T l → Finset 𝔸 → T.Tr (I.lab l) →
      RA.View 𝔸 × LPart 𝔸 Mem T.Fml → Prop =>
    (⟨RA.View 𝔸 × LPart 𝔸 Mem T.Fml, fun ρ => eraseL R ρ.2,
      fun D ρ => R.Cur ρ.1 ρ.2.1.1 ∧ supp (𝔸 := 𝔸) ρ.1 ⊆ D ∧ supp (𝔸 := 𝔸) ρ.2.1 ⊆ D, @s⟩ :
      SafeRel T)) h

end Ref

end SSA.Designated
