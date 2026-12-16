module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaFix.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaBetaLab.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaFix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFix.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}
  {l : S.LTy} {L : LTyRD16 T.parts Γ l}

section Parts

variable (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv)

include hlaw hR

/-- **fix-nat, from the typings of its parts** (equations.md 4.6): `s : K'`, `u : K` in the stoup
`k₀ : K'`, and `t : M` in the stoup `k' : K & M` give the two sides at `M`, and the equation. -/
theorem Graded.CDer.fixNat_of {b : Bool} {k k' k'' : S.LTy} {K' : LTyRD16 T.parts Γ k''}
    {K : LTyRD16 T.parts Γ k'} {M : LTyRD16 T.parts Γ k} {s : CTm9BA T Γ ξ l (.lab k'')}
    {u : CTm9BA T Γ ξ k'' (.lab k')} {t : CTm9BA T Γ ξ (.prod k' k) (.lab k)}
    (hs : Graded.CDer Sg 𝓔 Ax (.lab .part L s K')) (hu : Graded.CDerOn Sg 𝓔 Ax R (.lab .part K' u K))
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab .part (.prod K M) t M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) :=
  Graded.CDer.proof_fixNat_of hlaw hR hs hu ht

/-- **fix-diag, from the typings of its parts** (equations.md 4.6): `s : K` and `t : M` in the
stoup `k₂ : (K & M) & M` give the two sides at `M`, and the equation. -/
theorem Graded.CDer.fixDiag_of {b : Bool} {k k' : S.LTy} {K : LTyRD16 T.parts Γ k'}
    {M : LTyRD16 T.parts Γ k} {s : CTm9BA T Γ ξ l (.lab k')}
    {t : CTm9BA T Γ ξ (.prod (.prod k' k) k) (.lab k)}
    (hs : Graded.CDer Sg 𝓔 Ax (.lab .part L s K))
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab .part (.prod (.prod K M) M) t M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) :=
  Graded.CDer.proof_fixDiag_of hlaw hR hs ht

end Parts

/-- **A block typed at two types, and the right side of fix-nat.**  For `s` typed at
`K₁ = (x : A) ⇒ P₁ ! φ₁` and at `K₂ = (x : A) ⇒ P₂ ! φ₂`, the right side of fix-nat at
`u = ⟨k₀, k₀⟩` and `t = fst k'`, which is `fix s (k'. fst ⟨⟨fst k', fst k'⟩, snd k'⟩)`, has the
type `K₁ & K₂` of the left side `fix ⟨s, s⟩ (k'. fst k')`.  No one instance of the rule `fix`
gives it when no type of `s` is below `K₁` and `K₂`: it is the `meet` of the loop at the invariant
`K₁ & K₁` and of the loop at the invariant `K₂ & K₂`, each used at a type whose other component
cannot be entered. -/
theorem Graded.CDer.fix_pair_meet {A : S.Ty} {P₁ P₂ : CAssnD16 T (A :: Γ)} {φ₁ φ₂ : Fx}
    {s : CTm9BA T Γ ξ l (.lab (.arr A))} (h₁ : Graded.CDer Sg 𝓔 Ax (.lab .part L s (.arr A P₁ φ₁)))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.lab .part L s (.arr A P₂ φ₂))) :
    Graded.CDer Sg 𝓔 Ax (.lab .part L
      (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
      (.prod (.arr A P₁ φ₁) (.arr A P₂ φ₂))) :=
  Graded.CDer.proof_fix_pair_meet h₁ h₂

end Ref

end SSA
