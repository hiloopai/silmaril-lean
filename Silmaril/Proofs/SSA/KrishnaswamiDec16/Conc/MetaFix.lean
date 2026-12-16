module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFix.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}
  {l : S.LTy} {L : LTyRD16 T.parts Γ l}

section Parts

variable (hlaw : CLawD16.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv)

include hlaw hR

theorem CDerD16.proof_fixNat_of {b : Bool} {k k' k'' : S.LTy} {K' : LTyRD16 T.parts Γ k''}
    {K : LTyRD16 T.parts Γ k'} {M : LTyRD16 T.parts Γ k} {s : CTmD16 T Γ l (.lab k'')}
    {u : CTmD16 T Γ k'' (.lab k')} {t : CTmD16 T Γ (.prod k' k) (.lab k)}
    (hs : CDerD16 Sg 𝓔 Ax (.lab .part L s K')) (hu : CDerOnD16 Sg 𝓔 Ax R (.lab .part K' u K))
    (ht : CDerOnD16 Sg 𝓔 Ax R (.lab .part (.prod K M) t M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) := by
  have hus : CDerD16 Sg 𝓔 Ax (.lab .part L (u.ssubst s) K) :=
    hu.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _) hs
  have hu' : CDerD16 Sg 𝓔 Ax (.lab .part (.prod K' M) (u.ssubst (.fst .stoup)) K) :=
    hu.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _) (.fst .part (.stoup .part))
  have ht' := ht.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _)
    (CDerD16.pair .part hu' (.snd .part (.stoup .part)))
  exact .fixNat (.fix hus ht.toCDer) (.fix hs ht')

theorem CDerD16.proof_fixDiag_of {b : Bool} {k k' : S.LTy} {K : LTyRD16 T.parts Γ k'}
    {M : LTyRD16 T.parts Γ k} {s : CTmD16 T Γ l (.lab k')}
    {t : CTmD16 T Γ (.prod (.prod k' k) k) (.lab k)}
    (hs : CDerD16 Sg 𝓔 Ax (.lab .part L s K))
    (ht : CDerOnD16 Sg 𝓔 Ax R (.lab .part (.prod (.prod K M) M) t M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) := by
  have ht' := ht.ssubst_lab_of_noRoInv hlaw hR (Mode.Below.refl _)
    (CDerD16.pair .part (.stoup .part) (.snd .part (.stoup .part)) :
      CDerD16 Sg 𝓔 Ax (.lab .part (.prod K M) (.pair .stoup (.snd .stoup)) (.prod (.prod K M) M)))
  exact .fixDiag (.fix hs (.fix (.stoup .part) ht.toCDer)) (.fix hs ht')

end Parts

theorem CDerD16.proof_fix_pair_meet {A : S.Ty} {P₁ P₂ : CAssnD16 T (A :: Γ)} {φ₁ φ₂ : Fx}
    {s : CTmD16 T Γ l (.lab (.arr A))} (h₁ : CDerD16 Sg 𝓔 Ax (.lab .part L s (.arr A P₁ φ₁)))
    (h₂ : CDerD16 Sg 𝓔 Ax (.lab .part L s (.arr A P₂ φ₂))) :
    CDerD16 Sg 𝓔 Ax (.lab .part L
      (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
      (.prod (.arr A P₁ φ₁) (.arr A P₂ φ₂))) := by
  -- the loop at the invariant `K & K`, for a type `K` of `s`
  have loop : ∀ {P : CAssnD16 T (A :: Γ)} {φ : Fx}, CDerD16 Sg 𝓔 Ax (.lab .part L s (.arr A P φ)) →
      CDerD16 Sg 𝓔 Ax (.lab .part L
        (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
        (.prod (.arr A P φ) (.arr A P φ))) := fun h =>
    .fix h (.fst .part (.pair .part
      (.pair .part (.fst .part (.stoup .part)) (.fst .part (.stoup .part)))
      (.snd .part (.stoup .part))))
  have ha := CDerD16.subLab .part (loop h₁)
    (SubDD16.prod (SubDD16.refl _) (SubDD16.bot (φ' := Fx.one) (Q := AssnD16.bot) fun _ _ h => h))
  have hb := CDerD16.subLab .part (loop h₂)
    (SubDD16.prod (SubDD16.bot (φ' := Fx.one) (Q := AssnD16.bot) fun _ _ h => h) (SubDD16.refl _))
  refine .subLab .part (.meet .part ha hb) (SubDD16.prod (SubDD16.arr (fun _ _ h => Or.inl h) ?_)
    (SubDD16.arr (fun _ _ h => Or.inr h) ?_))
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩, fun h => ⟨h, trivial⟩⟩
  · exact ⟨fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩, fun h => ⟨trivial, h⟩⟩

end Ref

end SSA
