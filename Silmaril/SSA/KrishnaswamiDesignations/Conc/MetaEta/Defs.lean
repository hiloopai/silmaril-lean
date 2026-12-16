module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaEtaLab.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSimAt.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEta.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-! ### Every label term has the type of its shape that no label of it can be entered at -/

/-- A label type every domain of which entails `⊥`. -/
def LTyR.IsBot : {k : S.LTy} → LTyR I Γ k → Prop
  | _, .arr _ P _ => P.Entails .bot
  | _, .prod L M => IsBot L ∧ IsBot M
  | _, .top => True

/-- The label type of a shape with the domains `⊥` and the effect `φ`. -/
def LTyR.botOf (I : Interpretation 𝔸 𝒟 W) (Γ : Ctx S) (φ : Fx) : (k : S.LTy) → LTyR I Γ k
  | .arr A => .arr A .bot φ
  | .prod k k' => .prod (botOf I Γ φ k) (botOf I Γ φ k')
  | .top => .top

theorem LTyR.isBot_botOf (φ : Fx) : (k : S.LTy) → (LTyR.botOf I Γ φ k).IsBot
  | .arr _ => fun _ _ h => h
  | .prod k k' => ⟨isBot_botOf φ k, isBot_botOf φ k'⟩
  | .top => trivial

/-- A label type that cannot be entered is above every label type of its shape: the rule of
subtyping at a `⊥` domain. -/
theorem SubD.of_isBot : {k : S.LTy} → (L : LTyR I Γ k) → {M : LTyR I Γ k} → M.IsBot → SubD L M
  | _, .arr _ _ _, .arr _ _ _, h => .bot h
  | _, .prod L L', .prod _ _, h => .prod (of_isBot L h.1) (of_isBot L' h.2)
  | _, .top, .top, _ => .top

theorem LTyR.IsBot.wk {A : S.Ty} : {k : S.LTy} → {M : LTyR I Γ k} → M.IsBot →
    (M.wk (A := A)).IsBot
  | _, .arr _ _ _, h => fun _ _ hw => h _ hw
  | _, .prod _ _, h => ⟨h.1.wk, h.2.wk⟩
  | _, .top, _ => trivial

/-- What the lemma below says of a term: a label term has every type that cannot be entered. -/
def LabBot (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P → Prop
  | Γ, _, l, .lab k, t => ∀ (μ : Mode) (L : LTyR T.parts Γ l) (M : LTyR T.parts Γ k), M.IsBot →
      CDerOn Sg 𝓔 Ax R (.lab μ L t M)
  | _, _, _, .reg, _ => True

/-! ### ⇒-η -/

/-- What ⇒-η says of a label term and a type, from left to right. -/
def ArrEta (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ t : CTm T Γ ξ l (.lab (.arr A)),
      r = .app t.wk (.var .z) → CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))
  | _, _, _ => True

end Ref

end SSA.Designated
