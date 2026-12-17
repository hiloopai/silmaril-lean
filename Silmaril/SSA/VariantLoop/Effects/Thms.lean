module

public import Silmaril.SSA.VariantLoop.Defs
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderFix.Thms

/-! # Effects of the subject of a bounded loop

Apply **Neel Krishnaswami**'s run effect rule for total loops to
the semantic reading of O1. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.Pool.VariantLoop
open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {j l k : S.LTy} {B : S.Ty}
  {F : LTyR T.parts Γ j} {H : LTyR T.parts Γ l} {V : LTyR T.parts (B :: Γ) k}
  {a : CTm T Γ ξ j (.lab l)} {b : CTm T Γ ξ (.prod l k) (.lab k)}

/-- Forget the upper tree. Run validity of the subject retains the
partial post at the very same reservation. -/
theorem valid (hW : NomSepAlg.W1 A W) {K : PostL T l} {D : Finset A}
    {c d : T.Tr (I.lab l)} {q : LPart A W T.Fml} (h : TotalBounds.Bounds K D c d q) :
    ValidP K D c q := by
  obtain ⟨m, O, ho⟩ := SSA.Ref.exists_allows q.2
  exact h.1.validRuns hW (fun _ _ _ _ _ _ e => e) (h.2 m O ho).safeP.validP

theorem valid_lab (hW : NomSepAlg.W1 A W) (h : TotalBounds.Lab F a H) : (scRuns T).ValidLab F a H := by
  intro γ x q hq D hd hp
  obtain ⟨_, hb⟩ := h γ x
  exact valid hW (hb q hq D hd hp)

/-- Coverage and well-foundedness concern the total bound. Neither
is needed to propagate these effects of the subject. -/
theorem fix_effect (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {r : T.parts.ty B → T.parts.ty B → Prop}
    {hr : ∀ (π : FinPerm A) m n, r m n → r (π • m) (π • n)}
    (body : TotalBounds.Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    (ea : V4b3f8f5b.SC.CEffLabR F a H) (eb : V4b3f8f5b.SC.CEffLabR (LTyR.prod H.wk (V.lower r hr)) b.wkG V) :
    V4b3f8f5b.SC.CEffLabR F (.fix a b) V.ex :=
  V4b3f8f5b.SC.CEffLabR.fixTotal hE hI hW hL r hr ea eb (valid_lab hW body)

end SSA.Pool.VariantLoop
