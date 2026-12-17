module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaFix.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.MetaFix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFix.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}
  {l : S.LTy} {L : LTyR T.parts Γ l}

section Parts

variable (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv)
include hlaw hR

/-- **fix-nat, from the typings of its parts** (equations.md 4.6): `s : K'`, `u : K` in the stoup
`k₀ : K'`, and `t : M` in the stoup `k' : K & M` give the two sides at `M`, and the equation. -/
theorem CDer.fixNat_of {b : Bool} {k k' k'' : S.LTy} {K' : LTyR T.parts Γ k''}
    {K : LTyR T.parts Γ k'} {M : LTyR T.parts Γ k} {s : CTm T Γ ξ l (.lab k'')}
    {u : CTm T Γ ξ k'' (.lab k')} {t : CTm T Γ ξ (.prod k' k) (.lab k)}
    (hs : CDer 𝒪 𝓔 Ax (.lab .part L s K')) (hu : CDerOn 𝒪 𝓔 Ax R (.lab .part K' u K))
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod K M) t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) :=
  Proofs.CDer.fixNat_of hlaw hR hs hu ht

/-- **fix-diag, from the typings of its parts** (equations.md 4.6): `s : K` and `t : M` in the
stoup `k₂ : (K & M) & M` give the two sides at `M`, and the equation. -/
theorem CDer.fixDiag_of {b : Bool} {k k' : S.LTy} {K : LTyR T.parts Γ k'}
    {M : LTyR T.parts Γ k} {s : CTm T Γ ξ l (.lab k')}
    {t : CTm T Γ ξ (.prod (.prod k' k) k) (.lab k)}
    (hs : CDer 𝒪 𝓔 Ax (.lab .part L s K))
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod (.prod K M) M) t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) :=
  Proofs.CDer.fixDiag_of hlaw hR hs ht

end Parts

/-- **A block typed at two types, and the right side of fix-nat.**  For `s` typed at
`K₁ = (x : A) ⇒ P₁ ! φ₁` and at `K₂ = (x : A) ⇒ P₂ ! φ₂`, the right side of fix-nat at
`u = ⟨k₀, k₀⟩` and `t = fst k'`, which is `fix s (k'. fst ⟨⟨fst k', fst k'⟩, snd k'⟩)`, has the
type `K₁ & K₂` of the left side `fix ⟨s, s⟩ (k'. fst k')`.  No one instance of the rule `fix`
gives it when no type of `s` is below `K₁` and `K₂`: it is the `meet` of the loop at the invariant
`K₁ & K₁` and of the loop at the invariant `K₂ & K₂`, each used at a type whose other component
cannot be entered. -/
theorem CDer.fix_pair_meet {A : S.Ty} {P₁ P₂ : CAssn T (A :: Γ)} {φ₁ φ₂ : Fx}
    {s : CTm T Γ ξ l (.lab (.arr A))} (h₁ : CDer 𝒪 𝓔 Ax (.lab .part L s (.arr A P₁ φ₁)))
    (h₂ : CDer 𝒪 𝓔 Ax (.lab .part L s (.arr A P₂ φ₂))) :
    CDer 𝒪 𝓔 Ax (.lab .part L
      (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
      (.prod (.arr A P₁ φ₁) (.arr A P₂ φ₂))) :=
  Proofs.CDer.fix_pair_meet h₁ h₂

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDer
export SSA.V2cf150ea.Ref.CDer (fixDiag_of fixNat_of fix_pair_meet)
end SSA.V60339516.Ref.CDer
