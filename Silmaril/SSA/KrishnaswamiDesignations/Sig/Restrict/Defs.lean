module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Restrict.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Hom.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ThrSig.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Restrict.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open Ref

/-! ## The restriction of a model -/

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {𝒟' : S'.BaseDes} {W : Type}
  [NomSepAlg 𝔸 W]

/-- The step of an action that is `flip`. -/
theorem step_of_eq_flip (I' : Model 𝔸 𝒟' W) {g : S'.EOp} (e : g = I'.flip.op)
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
def restrict (I' : Model 𝔸 𝒟' W) (h : Sig.Hom S S') (𝒟 : S.BaseDes)
    (hf : h.eop 𝒟.flip.op = I'.flip.op) (hl : h.base 𝒟.loc = I'.loc) :
    Model 𝔸 𝒟 W where
  base := rebase h.base I'.base
  nom := fun b => I'.nom (h.base b)
  pop p a := TyDen.ofMap h.base I'.base _ (cast (congrArg (TyDen I'.base) (h.ptrg p))
    (I'.pop (h.pop p) (cast (congrArg (TyDen I'.base) (h.psrc p).symm)
      (TyDen.toMap h.base I'.base _ a))))
  pop_smul p π a := by
    rw [TyDen.toMap_smul, TyDen.cast_smul (h.psrc p).symm, I'.pop_smul,
      TyDen.cast_smul (h.ptrg p), TyDen.ofMap_smul]
  mach := I'.mach.restrict (h.actHom I'.base)
  flip_step a w := by
    rw [Machine.restrict_step]
    refine (congrArg (Option.map _) (I'.step_of_eq_flip hf _ w)).trans ?_
    refine congrArg some ?_
    ext o
    constructor
    · rintro ⟨o', ho' | ho', rfl⟩
      · left
        rw [ho']
        exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inl h.base I'.base 𝒟.flip.trg (h.etrg 𝒟.flip.op)
          (hf ▸ I'.flip.trg : S'.etrg (h.eop 𝒟.flip.op) = .sum .unit .unit))
      · right
        rw [ho']
        exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inr h.base I'.base 𝒟.flip.trg (h.etrg 𝒟.flip.op)
          (hf ▸ I'.flip.trg : S'.etrg (h.eop 𝒟.flip.op) = .sum .unit .unit))
    · rintro (ho | ho)
      · refine ⟨_, Or.inl rfl, ?_⟩
        rw [ho]
        exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inl h.base I'.base 𝒟.flip.trg (h.etrg 𝒟.flip.op)
          (hf ▸ I'.flip.trg : S'.etrg (h.eop 𝒟.flip.op) = .sum .unit .unit))
      · refine ⟨_, Or.inr rfl, ?_⟩
        rw [ho]
        exact congrArg (fun c => Res.mk ∅ (c, w)) (TyDen.ofMap_cast_inr h.base I'.base 𝒟.flip.trg (h.etrg 𝒟.flip.op)
          (hf ▸ I'.flip.trg : S'.etrg (h.eop 𝒟.flip.op) = .sum .unit .unit))
  ofName l := cast (congrArg I'.base hl.symm) (I'.ofName l)
  ofName_smul π l := by
    rw [I'.ofName_smul]
    exact TyDen.cast_base_smul hl.symm π _

variable (I' : Model 𝔸 𝒟' W) (h : Sig.Hom S S') (𝒟 : S.BaseDes)
  (hf : h.eop 𝒟.flip.op = I'.flip.op) (hl : h.base 𝒟.loc = I'.loc)

theorem restrict_mach :
    (I'.restrict h 𝒟 hf hl).mach = I'.mach.restrict (h.actHom I'.base) :=
  rfl

/-- (X2), for the machine of a model: the restriction of an equivariant machine is equivariant. -/
theorem restrict_equivariant (hM : I'.mach.Equivariant) :
    (I'.restrict h 𝒟 hf hl).mach.Equivariant :=
  Machine.restrict_equivariant hM (h.actHom I'.base)

/-- (X2), for the machine of a model: the restriction of a machine that invents no name invents
no name. -/
theorem restrict_noInvent (hM : I'.mach.NoInvent) :
    (I'.restrict h 𝒟 hf hl).mach.NoInvent :=
  Machine.restrict_noInvent hM (h.actHom I'.base)

theorem var_map : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) →
    (γ : (I'.restrict h 𝒟 hf hl).env Γ) →
    I'.var (x.map h) (EnvDen.toMap h.base I'.base Γ γ) =
      TyDen.toMap h.base I'.base A ((I'.restrict h 𝒟 hf hl).var x γ)
  | _ :: _, _, .z, _ => rfl
  | _ :: _, _, .s x, γ => var_map x γ.1

end Ref.Model

end SSA.Designated
