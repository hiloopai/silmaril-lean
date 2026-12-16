module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Restrict.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Sig.Restrict.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {B B' : Type}

namespace TyDen

variable (f : B → B') (base' : B' → Type)

theorem ofMap_toMap : (A : Ty B) → (a : TyDen (rebase f base') A) →
    ofMap f base' A (toMap f base' A a) = a :=
  proof_ofMap_toMap f base'

theorem toMap_ofMap : (A : Ty B) → (a : TyDen base' (A.map f)) →
    toMap f base' A (ofMap f base' A a) = a :=
  proof_toMap_ofMap f base'

variable [∀ b, Nominal 𝔸 (base' b)]

omit [Infinite 𝔸] in
theorem toMap_smul (π : FinPerm 𝔸) : (A : Ty B) → (a : TyDen (rebase f base') A) →
    toMap f base' A (π • a) = π • toMap f base' A a :=
  proof_toMap_smul f base' π

omit [Infinite 𝔸] in
theorem ofMap_smul (π : FinPerm 𝔸) : (A : Ty B) → (a : TyDen base' (A.map f)) →
    ofMap f base' A (π • a) = π • ofMap f base' A a :=
  proof_ofMap_smul f base' π

omit [Infinite 𝔸] in
/-- A cast along an equation between two types is equivariant. -/
theorem cast_smul {base : B → Type} [∀ b, Nominal 𝔸 (base b)] {A A' : Ty B} (e : A = A')
    (π : FinPerm 𝔸) (a : TyDen base A) :
    cast (congrArg (TyDen base) e) (π • a) = π • cast (congrArg (TyDen base) e) a := by
  subst e
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A cast along an equation between two base types is equivariant. -/
theorem cast_base_smul {base : B → Type} [∀ b, Nominal 𝔸 (base b)] {b b' : B} (e : b = b')
    (π : FinPerm 𝔸) (a : base b) :
    cast (congrArg base e) (π • a) = π • cast (congrArg base e) a := by
  subst e
  rfl

omit [∀ b, Nominal 𝔸 (base' b)] in
/-- The first result of `flip`, sent back. -/
theorem ofMap_cast_inl {T : Ty B} {T' : Ty B'} (eT : T = .sum .unit .unit) (e₁ : T' = T.map f)
    (e₂ : T' = .sum .unit .unit) :
    ofMap f base' T (cast (congrArg (TyDen base') e₁)
        (cast (congrArg (TyDen base') e₂.symm) (Sum.inl PUnit.unit))) =
      cast (congrArg (TyDen (rebase f base')) eT.symm) (Sum.inl PUnit.unit) := by
  subst eT
  subst e₁
  rfl

omit [∀ b, Nominal 𝔸 (base' b)] in
/-- The second result of `flip`, sent back. -/
theorem ofMap_cast_inr {T : Ty B} {T' : Ty B'} (eT : T = .sum .unit .unit) (e₁ : T' = T.map f)
    (e₂ : T' = .sum .unit .unit) :
    ofMap f base' T (cast (congrArg (TyDen base') e₁)
        (cast (congrArg (TyDen base') e₂.symm) (Sum.inr PUnit.unit))) =
      cast (congrArg (TyDen (rebase f base')) eT.symm) (Sum.inr PUnit.unit) := by
  subst eT
  subst e₁
  rfl

end TyDen

end Ref

open Ref

/-! ## The map of the signatures of actions -/

/-- **A morphism of signatures gives a map of the signatures of actions**: an action goes to its
image, an argument to itself at the type of the image, and a result of the image comes back. -/
def Sig.Hom.actHom {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} (h : Sig.Hom S S')
    (base' : S'.Base → Type) [∀ b, Nominal 𝔸 (base' b)] :
    ActSig.Hom 𝔸 (actSigOf S (rebase h.base base')) (actSigOf S' base') where
  kind := h.eop
  arg k a := cast (congrArg (TyDen base') (h.esrc k).symm) (TyDen.toMap h.base base' _ a)
  ret k b := TyDen.ofMap h.base base' _ (cast (congrArg (TyDen base') (h.etrg k)) b)
  arg_smul π k a :=
    (congrArg (cast (congrArg (TyDen base') (h.esrc k).symm))
      (TyDen.toMap_smul h.base base' π (S.esrc k) a)).trans (TyDen.cast_smul (h.esrc k).symm π _)
  ret_smul π k b :=
    (congrArg (TyDen.ofMap h.base base' (S.etrg k)) (TyDen.cast_smul (h.etrg k) π b)).trans
      (TyDen.ofMap_smul h.base base' π (S.etrg k) _)

/-! ## The restriction of a model -/

namespace Ref.ModelD16

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- The step of an action that is `flip`. -/
theorem step_of_eq_flip (I' : ModelD16 𝔸 S' W) {g : S'.EOp} (e : g = I'.flip.op)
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
