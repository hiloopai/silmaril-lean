module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaFix.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFix.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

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

theorem Graded.CDer.proof_fixNat_of {b : Bool} {k k' k'' : S.LTy} {K' : LTyRD16 T.parts Γ k''}
    {K : LTyRD16 T.parts Γ k'} {M : LTyRD16 T.parts Γ k} {s : CTm9BA T Γ ξ l (.lab k'')}
    {u : CTm9BA T Γ ξ k'' (.lab k')} {t : CTm9BA T Γ ξ (.prod k' k) (.lab k)}
    (hs : Graded.CDer Sg 𝓔 Ax (.lab .part L s K')) (hu : Graded.CDerOn Sg 𝓔 Ax R (.lab .part K' u K))
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab .part (.prod K M) t M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) := by
  have hus : Graded.CDer Sg 𝓔 Ax (.lab .part L (u.ssubst s) K) :=
    hu.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _) hs
  have hu' : Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K' M) (u.ssubst (.fst .stoup)) K) :=
    hu.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _) (.fst .part (.stoup .part))
  have ht' := ht.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _)
    (Graded.CDer.pair .part hu' (.snd .part (.stoup .part)))
  exact .fixNat (.fix hus ht.toCDer) (.fix hs ht')

theorem Graded.CDer.proof_fixDiag_of {b : Bool} {k k' : S.LTy} {K : LTyRD16 T.parts Γ k'}
    {M : LTyRD16 T.parts Γ k} {s : CTm9BA T Γ ξ l (.lab k')}
    {t : CTm9BA T Γ ξ (.prod (.prod k' k) k) (.lab k)}
    (hs : Graded.CDer Sg 𝓔 Ax (.lab .part L s K))
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab .part (.prod (.prod K M) M) t M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) := by
  have ht' := ht.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _)
    (Graded.CDer.pair .part (.stoup .part) (.snd .part (.stoup .part)) :
      Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M) (.pair .stoup (.snd .stoup)) (.prod (.prod K M) M)))
  exact .fixDiag (.fix hs (.fix (.stoup .part) ht.toCDer)) (.fix hs ht')

end Parts

theorem Graded.CDer.proof_fix_pair_meet {A : S.Ty} {P₁ P₂ : CAssnD16 T (A :: Γ)} {φ₁ φ₂ : Fx}
    {s : CTm9BA T Γ ξ l (.lab (.arr A))} (h₁ : Graded.CDer Sg 𝓔 Ax (.lab .part L s (.arr A P₁ φ₁)))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.lab .part L s (.arr A P₂ φ₂))) :
    Graded.CDer Sg 𝓔 Ax (.lab .part L
      (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
      (.prod (.arr A P₁ φ₁) (.arr A P₂ φ₂))) := by
  -- the loop at the invariant `K & K`, for a type `K` of `s`
  have loop : ∀ {P : CAssnD16 T (A :: Γ)} {φ : Fx}, Graded.CDer Sg 𝓔 Ax (.lab .part L s (.arr A P φ)) →
      Graded.CDer Sg 𝓔 Ax (.lab .part L
        (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
        (.prod (.arr A P φ) (.arr A P φ))) := fun h =>
    .fix h (.fst .part (.pair .part
      (.pair .part (.fst .part (.stoup .part)) (.fst .part (.stoup .part)))
      (.snd .part (.stoup .part))))
  have ha := Graded.CDer.subLab .part (loop h₁)
    (SubDD16.prod (SubDD16.refl _) (SubDD16.bot (φ' := Fx.one) (Q := AssnD16.bot) fun _ _ h => h))
  have hb := Graded.CDer.subLab .part (loop h₂)
    (SubDD16.prod (SubDD16.bot (φ' := Fx.one) (Q := AssnD16.bot) fun _ _ h => h) (SubDD16.refl _))
  refine .subLab .part (.meet .part ha hb) (SubDD16.prod (SubDD16.arr (fun _ _ h => Or.inl h) ?_)
    (SubDD16.arr (fun _ _ h => Or.inr h) ?_))
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩⟩
  · exact ⟨fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩⟩

end Ref

end SSA
