module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaEtaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEta.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

/-! ### Every label term has the type of its shape that no label of it can be entered at -/

/-- A label type every domain of which entails `⊥`. -/
def LTyRD16.IsBot : {k : S.LTy} → LTyRD16 I Γ k → Prop
  | _, .arr _ P _ => P.Entails .bot
  | _, .prod L M => IsBot L ∧ IsBot M
  | _, .top => True

/-- The label type of a shape with the domains `⊥` and the effect `φ`. -/
def LTyRD16.botOf (I : ModelD16 𝔸 S W) (Γ : Ctx S) (φ : Fx) : (k : S.LTy) → LTyRD16 I Γ k
  | .arr A => .arr A .bot φ
  | .prod k k' => .prod (botOf I Γ φ k) (botOf I Γ φ k')
  | .top => .top

theorem LTyRD16.isBot_botOf (φ : Fx) : (k : S.LTy) → (LTyRD16.botOf I Γ φ k).IsBot
  | .arr _ => fun _ _ h => h
  | .prod k k' => ⟨isBot_botOf φ k, isBot_botOf φ k'⟩
  | .top => trivial

/-- A label type that cannot be entered is above every label type of its shape: the rule of
subtyping at a `⊥` domain. -/
theorem SubDD16.of_isBot : {k : S.LTy} → (L : LTyRD16 I Γ k) → {M : LTyRD16 I Γ k} → M.IsBot → SubDD16 L M
  | _, .arr _ _ _, .arr _ _ _, h => .bot h
  | _, .prod L L', .prod _ _, h => .prod (of_isBot L h.1) (of_isBot L' h.2)
  | _, .top, .top, _ => .top

theorem LTyRD16.IsBot.wk {A : S.Ty} : {k : S.LTy} → {M : LTyRD16 I Γ k} → M.IsBot →
    (M.wk (A := A)).IsBot
  | _, .arr _ _ _, h => fun _ _ hw => h _ hw
  | _, .prod _ _, h => ⟨h.1.wk, h.2.wk⟩
  | _, .top, _ => trivial

/-- The rules of the formers of label terms. -/
def CRuleD16.isLabFormer : CRuleD16 → Bool
  | .stoup | .fst | .snd | .pair | .top | .lam | .fix | .fixTotal | .sletLab => true
  | _ => false

theorem CRuleD16.noRoInv_of_isLabFormer (c : CRuleD16) (h : c.isLabFormer = true) :
    CRuleD16.NoRoInv c := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

/-- What the lemma below says of a term: a label term has every type that cannot be entered. -/
def LabBotD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → Prop
  | Γ, l, .lab k, t => ∀ (μ : Mode) (L : LTyRD16 T.parts Γ l) (M : LTyRD16 T.parts Γ k), M.IsBot →
      CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M)
  | _, _, .reg, _ => True

/-! ### ⇒-η -/

/-- What ⇒-η says of a label term and a type, from left to right. -/
def ArrEtaD16 (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTmD16 T Γ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ t : CTmD16 T Γ l (.lab (.arr A)),
      r = .app t.wk (.var .z) → CDerOnD16 Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))
  | _, _, _ => True

end Ref

end SSA
