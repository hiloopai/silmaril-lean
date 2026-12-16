module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesStep.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/RulesStep.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S}

/-- A specification of an action: a ghost sort, a precondition for each argument and ghost,
and a postcondition for these and each result.  Both are equivariant. -/
structure Spec (I : Interpretation 𝔸 𝒟 W) (f : S.EOp) where
  G : S.Ty
  pre : I.ty (S.esrc f) → I.ty G → Set W
  post : I.ty (S.esrc f) → I.ty G → I.ty (S.etrg f) → Set W
  pre_smul : ∀ (π : FinPerm 𝔸) a b h, h ∈ pre a b → π • h ∈ pre (π • a) (π • b)
  post_smul : ∀ (π : FinPerm 𝔸) a b x h, h ∈ post a b x → π • h ∈ post (π • a) (π • b) (π • x)

namespace Spec

variable {f : S.EOp} (sp : Spec I f)

/-- `Pre_f[v, e]` -/
def preAt (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) : Assn I Γ :=
  ⟨fun γ => sp.pre (I.val v γ) (I.val e γ), fun π γ h hh => by
    rw [I.val_smul, I.val_smul]
    exact sp.pre_smul π _ _ h hh⟩

/-- `Post_f[v, e, x]`, over the context extended by the result. -/
def postAt (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) : Assn I (S.etrg f :: Γ) :=
  ⟨fun γ => sp.post (I.val v γ.1) (I.val e γ.1) γ.2, fun π γ h hh => by
    show π • h ∈ sp.post (I.val v (π • γ.1)) (I.val e (π • γ.1)) (π • γ.2)
    rw [I.val_smul, I.val_smul]
    exact sp.post_smul π _ _ _ h hh⟩

variable {I : Model 𝔸 𝒟 W} (sp : Spec I♭ f)

/-- (I2) and (I0) for the action; with `fr`, the names of the result are private. -/
def Valid (fr : Prop) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (b : I.ty sp.G) (h : W), h ∈ sp.pre a b →
    ∀ g w, Join h g w → ∃ O, I.mach.step ⟨f, a⟩ w = some O ∧ O ≠ ∅ ∧
      ∀ o ∈ O, ∃ (B : Finset 𝔸) (x : I.ty (S.etrg f)) (h' w' : W), o = Res.mk B (x, w') ∧
        Disjoint B (supp a ∪ supp b ∪ supp h ∪ supp g) ∧ Join h' g w' ∧
        h' ∈ sp.post a b x ∧
        supp (x, h') ⊆ supp a ∪ supp b ∪ supp h ∪ B ∧ (fr → supp x ⊆ B)

end Spec

variable {I : Model 𝔸 𝒟 W}

/-- (I6): the step of a read-only action is a fault or one outcome that changes nothing. -/
def Model.ReadOnly (I : Model 𝔸 𝒟 W) (f : S.EOp) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (w : W) O, I.mach.step ⟨f, a⟩ w = some O →
    ∃ b : I.ty (S.etrg f), O = {Res.mk ∅ (b, w)}

/-- (I7): a deterministic action has at most one outcome. -/
def Model.Deterministic (I : Model 𝔸 𝒟 W) (f : S.EOp) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (w : W) O, I.mach.step ⟨f, a⟩ w = some O → ∀ o ∈ O, ∀ o' ∈ O, o = o'

end Ref

end SSA.Designated
