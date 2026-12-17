module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaFix.Thms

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

theorem Proofs.CDer.fixNat_of {b : Bool} {k k' k'' : S.LTy} {K' : LTyR T.parts Γ k''}
    {K : LTyR T.parts Γ k'} {M : LTyR T.parts Γ k} {s : CTm T Γ ξ l (.lab k'')}
    {u : CTm T Γ ξ k'' (.lab k')} {t : CTm T Γ ξ (.prod k' k) (.lab k)}
    (hs : CDer 𝒪 𝓔 Ax (.lab .part L s K')) (hu : CDerOn 𝒪 𝓔 Ax R (.lab .part K' u K))
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod K M) t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) := by
  have hus : CDer 𝒪 𝓔 Ax (.lab .part L (u.ssubst s) K) :=
    hu.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _) hs
  have hu' : CDer 𝒪 𝓔 Ax (.lab .part (.prod K' M) (u.ssubst (.fst .stoup)) K) :=
    hu.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _) (.fst .part (.stoup .part))
  have ht' := ht.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _)
    (V60339516.Ref.CDer.pair .part hu' (.snd .part (.stoup .part)))
  exact .fixNat (.fix hus ht.toCDer) (.fix hs ht')

theorem Proofs.CDer.fixDiag_of {b : Bool} {k k' : S.LTy} {K : LTyR T.parts Γ k'}
    {M : LTyR T.parts Γ k} {s : CTm T Γ ξ l (.lab k')}
    {t : CTm T Γ ξ (.prod (.prod k' k) k) (.lab k)}
    (hs : CDer 𝒪 𝓔 Ax (.lab .part L s K))
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod (.prod K M) M) t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) := by
  have ht' := ht.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _)
    (V60339516.Ref.CDer.pair .part (.stoup .part) (.snd .part (.stoup .part)) :
      CDer 𝒪 𝓔 Ax (.lab .part (.prod K M) (.pair .stoup (.snd .stoup)) (.prod (.prod K M) M)))
  exact .fixDiag (.fix hs (.fix (.stoup .part) ht.toCDer)) (.fix hs ht')

end Parts

theorem Proofs.CDer.fix_pair_meet {A : S.Ty} {P₁ P₂ : CAssn T (A :: Γ)} {φ₁ φ₂ : Fx}
    {s : CTm T Γ ξ l (.lab (.arr A))} (h₁ : CDer 𝒪 𝓔 Ax (.lab .part L s (.arr A P₁ φ₁)))
    (h₂ : CDer 𝒪 𝓔 Ax (.lab .part L s (.arr A P₂ φ₂))) :
    CDer 𝒪 𝓔 Ax (.lab .part L
      (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
      (.prod (.arr A P₁ φ₁) (.arr A P₂ φ₂))) := by
  -- the loop at the invariant `K & K`, for a type `K` of `s`
  have loop : ∀ {P : CAssn T (A :: Γ)} {φ : Fx}, CDer 𝒪 𝓔 Ax (.lab .part L s (.arr A P φ)) →
      CDer 𝒪 𝓔 Ax (.lab .part L
        (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
        (.prod (.arr A P φ) (.arr A P φ))) := fun h =>
    .fix h (.fst .part (.pair .part
      (.pair .part (.fst .part (.stoup .part)) (.fst .part (.stoup .part)))
      (.snd .part (.stoup .part))))
  have ha := V60339516.Ref.CDer.subLab .part (loop h₁)
    (SubD.prod (SubD.refl _) (SubD.bot (φ' := Fx.one) (Q := Assn.bot) fun _ _ h => h))
  have hb := V60339516.Ref.CDer.subLab .part (loop h₂)
    (SubD.prod (SubD.bot (φ' := Fx.one) (Q := Assn.bot) fun _ _ h => h) (SubD.refl _))
  refine .subLab .part (.meet .part ha hb) (SubD.prod (SubD.arr (fun _ _ h => Or.inl h) ?_)
    (SubD.arr (fun _ _ h => Or.inr h) ?_))
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩⟩
  · exact ⟨fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩⟩

end SSA.V2cf150ea.Ref
