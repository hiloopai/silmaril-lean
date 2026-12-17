module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaFix.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFix.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}
  {l : S.LTy} {L : LTyR T.parts Γ l}

section Parts

variable (hlaw : CLaw.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv)

include hlaw hR

theorem CDer.proof_fixNat_of {b : Bool} {k k' k'' : S.LTy} {K' : LTyR T.parts Γ k''}
    {K : LTyR T.parts Γ k'} {M : LTyR T.parts Γ k} {s : CTm T Γ ξ l (.lab k'')}
    {u : CTm T Γ ξ k'' (.lab k')} {t : CTm T Γ ξ (.prod k' k) (.lab k)}
    (hs : CDer Sg 𝓔 Ax (.lab .part L s K')) (hu : CDerOn Sg 𝓔 Ax R (.lab .part K' u K))
    (ht : CDerOn Sg 𝓔 Ax R (.lab .part (.prod K M) t M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) := by
  have hus : CDer Sg 𝓔 Ax (.lab .part L (u.ssubst s) K) :=
    hu.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _) hs
  have hu' : CDer Sg 𝓔 Ax (.lab .part (.prod K' M) (u.ssubst (.fst .stoup)) K) :=
    hu.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _) (.fst .part (.stoup .part))
  have ht' := ht.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _)
    (CDer.pair .part hu' (.snd .part (.stoup .part)))
  exact .fixNat (.fix hus ht.toCDer) (.fix hs ht')

theorem CDer.proof_fixDiag_of {b : Bool} {k k' : S.LTy} {K : LTyR T.parts Γ k'}
    {M : LTyR T.parts Γ k} {s : CTm T Γ ξ l (.lab k')}
    {t : CTm T Γ ξ (.prod (.prod k' k) k) (.lab k)}
    (hs : CDer Sg 𝓔 Ax (.lab .part L s K))
    (ht : CDerOn Sg 𝓔 Ax R (.lab .part (.prod (.prod K M) M) t M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) := by
  have ht' := ht.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _)
    (CDer.pair .part (.stoup .part) (.snd .part (.stoup .part)) :
      CDer Sg 𝓔 Ax (.lab .part (.prod K M) (.pair .stoup (.snd .stoup)) (.prod (.prod K M) M)))
  exact .fixDiag (.fix hs (.fix (.stoup .part) ht.toCDer)) (.fix hs ht')

end Parts

theorem CDer.proof_fix_pair_meet {A : S.Ty} {P₁ P₂ : CAssn T (A :: Γ)} {φ₁ φ₂ : Fx}
    {s : CTm T Γ ξ l (.lab (.arr A))} (h₁ : CDer Sg 𝓔 Ax (.lab .part L s (.arr A P₁ φ₁)))
    (h₂ : CDer Sg 𝓔 Ax (.lab .part L s (.arr A P₂ φ₂))) :
    CDer Sg 𝓔 Ax (.lab .part L
      (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
      (.prod (.arr A P₁ φ₁) (.arr A P₂ φ₂))) := by
  -- the loop at the invariant `K & K`, for a type `K` of `s`
  have loop : ∀ {P : CAssn T (A :: Γ)} {φ : Fx}, CDer Sg 𝓔 Ax (.lab .part L s (.arr A P φ)) →
      CDer Sg 𝓔 Ax (.lab .part L
        (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
        (.prod (.arr A P φ) (.arr A P φ))) := fun h =>
    .fix h (.fst .part (.pair .part
      (.pair .part (.fst .part (.stoup .part)) (.fst .part (.stoup .part)))
      (.snd .part (.stoup .part))))
  have ha := CDer.subLab .part (loop h₁)
    (SubD.prod (SubD.refl _) (SubD.bot (φ' := Fx.one) (Q := Assn.bot) fun _ _ h => h))
  have hb := CDer.subLab .part (loop h₂)
    (SubD.prod (SubD.bot (φ' := Fx.one) (Q := Assn.bot) fun _ _ h => h) (SubD.refl _))
  refine .subLab .part (.meet .part ha hb) (SubD.prod (SubD.arr (fun _ _ h => Or.inl h) ?_)
    (SubD.arr (fun _ _ h => Or.inr h) ?_))
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩⟩
  · exact ⟨fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩⟩

end Ref

end SSA.RunOrder
