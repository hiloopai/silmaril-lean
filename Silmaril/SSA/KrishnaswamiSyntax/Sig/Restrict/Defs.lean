module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Restrict.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Restrict.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom

open Ref

/-! ## The restriction of a model -/

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- The step of an action that is `flip`. -/
theorem step_of_eq_flip (I' : Model 𝔸 S' W) {g : S'.EOp} (e : g = I'.flip.op)
    (a : TyDen I'.base (S'.esrc g)) (w : W) :
    I'.mach.step ⟨g, a⟩ w = some {o |
      o = Res.mk ∅ (cast (congrArg (TyDen I'.base) (e ▸ I'.flip.trg :
          S'.etrg g = .sum .unit .unit).symm) (Sum.inl PUnit.unit), w) ∨
      o = Res.mk ∅ (cast (congrArg (TyDen I'.base) (e ▸ I'.flip.trg :
          S'.etrg g = .sum .unit .unit).symm) (Sum.inr PUnit.unit), w)} := by
  subst e
  exact I'.flip_step a w

/-- **The restriction `h*I'` of a model along a morphism of signatures** that keeps `flip` and
`Loc`. -/
def restrict (I' : Model 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
    (hf : h.eop flip.op = I'.flip.op) (loc : S.Base) (hl : h.base loc = I'.loc) :
    Model 𝔸 S W where
  base := rebase h.base I'.base
  nom := fun b => I'.nom (h.base b)
  pop p a := TyDen.ofMap h.base I'.base _ (cast (congrArg (TyDen I'.base) (h.ptrg p))
    (I'.pop (h.pop p) (cast (congrArg (TyDen I'.base) (h.psrc p).symm)
      (TyDen.toMap h.base I'.base _ a))))
  pop_smul p π a := by
    rw [TyDen.toMap_smul, TyDen.cast_smul (h.psrc p).symm, I'.pop_smul,
      TyDen.cast_smul (h.ptrg p), TyDen.ofMap_smul]
  mach := I'.mach.restrict (h.actHom I'.base)
  flip := flip
  flip_step a w := by
    rw [Machine.restrict_step]
    refine (congrArg (Option.map _) (I'.step_of_eq_flip hf _ w)).trans ?_
    refine congrArg some ?_
    ext o
    constructor
    · rintro ⟨o', ho' | ho', rfl⟩
      · left
        rw [ho']
        exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inl h.base I'.base flip.trg (h.etrg flip.op)
          (hf ▸ I'.flip.trg : S'.etrg (h.eop flip.op) = .sum .unit .unit))
      · right
        rw [ho']
        exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inr h.base I'.base flip.trg (h.etrg flip.op)
          (hf ▸ I'.flip.trg : S'.etrg (h.eop flip.op) = .sum .unit .unit))
    · rintro (ho | ho)
      · refine ⟨_, Or.inl rfl, ?_⟩
        rw [ho]
        exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inl h.base I'.base flip.trg (h.etrg flip.op)
          (hf ▸ I'.flip.trg : S'.etrg (h.eop flip.op) = .sum .unit .unit))
      · refine ⟨_, Or.inr rfl, ?_⟩
        rw [ho]
        exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inr h.base I'.base flip.trg (h.etrg flip.op)
          (hf ▸ I'.flip.trg : S'.etrg (h.eop flip.op) = .sum .unit .unit))
  loc := loc
  ofName l := cast (congrArg I'.base hl.symm) (I'.ofName l)
  ofName_smul π l := by
    rw [I'.ofName_smul]
    exact TyDen.cast_base_smul hl.symm π _

variable (I' : Model 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
  (hf : h.eop flip.op = I'.flip.op) (loc : S.Base) (hl : h.base loc = I'.loc)

theorem restrict_mach :
    (I'.restrict h flip hf loc hl).mach = I'.mach.restrict (h.actHom I'.base) :=
  rfl

/-- (X2), for the machine of a model: the restriction of an equivariant machine is equivariant. -/
theorem restrict_equivariant (hM : I'.mach.Equivariant) :
    (I'.restrict h flip hf loc hl).mach.Equivariant :=
  Machine.restrict_equivariant hM (h.actHom I'.base)

/-- (X2), for the machine of a model: the restriction of a machine that invents no name invents
no name. -/
theorem restrict_noInvent (hM : I'.mach.NoInvent) :
    (I'.restrict h flip hf loc hl).mach.NoInvent :=
  Machine.restrict_noInvent hM (h.actHom I'.base)

theorem var_map : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) →
    (γ : (I'.restrict h flip hf loc hl).env Γ) →
    I'.var (x.map h) (EnvDen.toMap h.base I'.base Γ γ) =
      TyDen.toMap h.base I'.base A ((I'.restrict h flip hf loc hl).var x γ)
  | _ :: _, _, .z, _ => rfl
  | _ :: _, _, .s x, γ => var_map x γ.1

end Ref.Model

end SSA.Interpreted
