module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Restrict.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Sig.Restrict.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom

open Ref

namespace Ref.ModelD16

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {W : Type} [NomSepAlg 𝔸 W]

theorem restrict_flip_step (I' : ModelD16 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
    (hf : h.eop flip.op = I'.flip.op)
    (a : TyDen (rebase h.base I'.base) (S.esrc flip.op)) (w : W) :
    (I'.mach.restrict (h.actHom I'.base)).step ⟨flip.op, a⟩ w =
      some {o | o = Res.mk ∅ (flip.inl (rebase h.base I'.base), w) ∨
        o = Res.mk ∅ (flip.inr (rebase h.base I'.base), w)} :=
  proof_restrict_flip_step I' h flip hf a w

/-- **The restriction `h*I'` of a model along a morphism of signatures** that keeps `flip` and
`Loc`. -/
def restrict (I' : ModelD16 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
    (hf : h.eop flip.op = I'.flip.op) (loc : S.Base) (hl : h.base loc = I'.loc) :
    ModelD16 𝔸 S W where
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
  flip_step := restrict_flip_step I' h flip hf
  loc := loc
  ofName l := cast (congrArg I'.base hl.symm) (I'.ofName l)
  ofName_smul π l := by
    rw [I'.ofName_smul]
    exact TyDen.cast_base_smul hl.symm π _

variable (I' : ModelD16 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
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

end Ref.ModelD16

end SSA
