module

public import Silmaril.SSA.Krishnaswami.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLawWeaken.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEta.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-! ### Every label term has the type of its shape that no label of it can be entered at -/

/-- A label type every domain of which entails `⊥`. -/
def LTyR.IsBot : {k : S.LTy} → LTyR I Γ k → Prop
  | _, .arr _ P _ => P.Entails .bot
  | _, .prod L M => IsBot L ∧ IsBot M
  | _, .top => True

/-- The label type of a shape with the domains `⊥` and the effect `φ`. -/
def LTyR.botOf (I : Model 𝔸 S W) (Γ : Ctx S) (φ : Fx) : (k : S.LTy) → LTyR I Γ k
  | .arr A => .arr A .bot φ
  | .prod k k' => .prod (botOf I Γ φ k) (botOf I Γ φ k')
  | .top => .top

theorem LTyR.isBot_botOf (φ : Fx) : (k : S.LTy) → (LTyR.botOf I Γ φ k).IsBot
  | .arr _ => fun _ _ h => h
  | .prod k k' => ⟨isBot_botOf φ k, isBot_botOf φ k'⟩
  | .top => trivial

/-- A label type that cannot be entered is above every label type of its shape: the rule of
subtyping at a `⊥` domain. -/
theorem SubDRev.of_isBot : {k : S.LTy} → (L : LTyR I Γ k) → {M : LTyR I Γ k} → M.IsBot → SubDRev L M
  | _, .arr _ _ _, .arr _ _ _, h => .bot h
  | _, .prod L L', .prod _ _, h => .prod (of_isBot L h.1) (of_isBot L' h.2)
  | _, .top, .top, _ => .top

theorem LTyR.IsBot.wk {A : S.Ty} : {k : S.LTy} → {M : LTyR I Γ k} → M.IsBot →
    (M.wk (A := A)).IsBot
  | _, .arr _ _ _, h => fun _ _ hw => h _ hw
  | _, .prod _ _, h => ⟨h.1.wk, h.2.wk⟩
  | _, .top, _ => trivial

/-- The rules of the formers of label terms. -/
def CRuleRev.isLabFormer : CRuleRev → Bool
  | .stoup | .fst | .snd | .pair | .top | .lam | .fix | .fixTotal | .sletLab => true
  | _ => false

theorem CRuleRev.noRoInv_of_isLabFormer (c : CRuleRev) (h : c.isLabFormer = true) :
    CRuleRev.NoRoInv c := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

/-- What the lemma below says of a term: a label term has every type that cannot be entered. -/
def LabBot (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (R : CRuleRev → Prop) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → Prop
  | Γ, l, .lab k, t => ∀ (μ : Mode) (L : LTyR T.parts Γ l) (M : LTyR T.parts Γ k), M.IsBot →
      CDerOnRev Sg 𝓔 Ax R (.lab μ L t M)
  | _, _, .reg, _ => True

/-! ### ⇒-η -/

/-- What ⇒-η says of a label term and a type, from left to right. -/
def ArrEtaRev (Sg : Specs I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (R : CRuleRev → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ t : CTm T Γ l (.lab (.arr A)),
      r = .app t.wk (.var .z) → CDerOnRev Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))
  | _, _, _ => True

end Ref

end SSA
