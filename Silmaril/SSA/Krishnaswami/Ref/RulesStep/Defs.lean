module

public import Silmaril.SSA.Krishnaswami.Ref.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/RulesStep.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The typing rules of the actions and of the ghost operations (theory 6.2; note 3.6, 3.8)

* `Spec I f`: a specification `{ α : G. Pre } f(u) { x. Post }` of an action.
* `Spec.Valid`: (I2) for the action, with (I0): the step from a state with a part in the
  precondition is a non-empty set of outcomes, each in the postcondition, in every frame.  With
  `fr`, also (I7) for a fresh action: the names of the result are private.
* `Model.ReadOnly`, `Model.Deterministic`: (I6) and (I7) for an action.
* `ValidReg.op`, `ValidReg.opFresh` (alloc-fresh is its instance at `alloc`),
  `ValidReg.inhale`, `ValidReg.exhale`, `ValidReg.observe`, `ValidReg.new`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

/-- A specification of an action: a ghost sort, a precondition for each argument and ghost,
and a postcondition for these and each result.  Both are equivariant. -/
structure Spec (I : Model 𝔸 S W) (f : S.EOp) where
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

/-- (I2) and (I0) for the action; with `fr`, the names of the result are private. -/
def Valid (fr : Prop) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (b : I.ty sp.G) (h : W), h ∈ sp.pre a b →
    ∀ g w, Join h g w → ∃ O, I.mach.step ⟨f, a⟩ w = some O ∧ O ≠ ∅ ∧
      ∀ o ∈ O, ∃ (B : Finset 𝔸) (x : I.ty (S.etrg f)) (h' w' : W), o = Res.mk B (x, w') ∧
        Disjoint B (supp a ∪ supp b ∪ supp h ∪ supp g) ∧ Join h' g w' ∧
        h' ∈ sp.post a b x ∧
        supp (x, h') ⊆ supp a ∪ supp b ∪ supp h ∪ B ∧ (fr → supp x ⊆ B)

end Spec

/-- (I6): the step of a read-only action is a fault or one outcome that changes nothing. -/
def Model.ReadOnly (I : Model 𝔸 S W) (f : S.EOp) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (w : W) O, I.mach.step ⟨f, a⟩ w = some O →
    ∃ b : I.ty (S.etrg f), O = {Res.mk ∅ (b, w)}

/-- (I7): a deterministic action has at most one outcome. -/
def Model.Deterministic (I : Model 𝔸 S W) (f : S.EOp) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (w : W) O, I.mach.step ⟨f, a⟩ w = some O → ∀ o ∈ O, ∀ o' ∈ O, o = o'

end Ref

end SSA
