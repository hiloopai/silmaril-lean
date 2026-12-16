module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Le.Thms

/-!
# Compatibility of safety interfaces at lifted specifications

Silmaril corollaries of Neel Krishnaswami's operation law in *ssa-v2*.
See `docs/ssa/ssa-v2/krishnaswami-op-specs.md`.
-/

@[expose] public section

namespace SSA.Specified.Ref

open Nom SepAlg Designated.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {Sg : Specs I} {μ : Mode}

/-- For a family of lifted specifications, the two operation clauses agree. -/
theorem SafeRel.op_lift_iff (R : Designated.Ref.SafeRel T) (G : Specs I) :
    SafeRel.Op R G.lift ↔ Designated.Ref.SafeRel.Op R G :=
  forall_congr' (fun f => R.opXAt_lift_iff (G.sp f) (G.fresh f))

/-- Keep the relation and change only the proof of the operation clause. -/
def Safety.ofOrdinary (A : Designated.Ref.Safety T Sg μ) : Safety T Sg.lift μ :=
  { A with op := (SafeRel.op_lift_iff A.toSafeRel Sg).2 A.op }

/-- Recover the ordinary operation clause at the lift. -/
def Safety.toOrdinary (A : Safety T Sg.lift μ) : Designated.Ref.Safety T Sg μ :=
  { A with op := (SafeRel.op_lift_iff A.toSafeRel Sg).1 A.op }

/-- A change of safety interface at either mode, with both round trips. -/
def Safety.liftEquiv (T : ThrModel I 𝒩) (G : Specs I) (m : Mode) :
    Designated.Ref.Safety T G m ≃ Safety T G.lift m where
  toFun := Safety.ofOrdinary
  invFun := Safety.toOrdinary
  left_inv _ := rfl
  right_inv _ := rfl

/-- The change of interface preserves the total-to-partial validity proof. -/
def Safety.Moded.liftEquiv (T : ThrModel I 𝒩) (G : Specs I) :
    Designated.Ref.Safety.Moded T G ≃ Safety.Moded T G.lift where
  toFun A := ⟨fun m => Safety.ofOrdinary (A.rel m), A.forget⟩
  invFun A := ⟨fun m => Safety.toOrdinary (A.rel m), A.forget⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The choice premise at the lift is exactly the ordinary choice premise. -/
theorem OpSpecs.flipEmp_lift_iff (G : Specs I) (T : ThrModel I 𝒩) :
    (G.lift (T := T)).FlipEmp ↔ G.FlipEmp T :=
  ⟨fun h {_} ξ P =>
    let ⟨_, e, _, _, pre, post⟩ := h ξ P
    ⟨e, pre, post⟩, Specs.FlipEmp.lift⟩

end SSA.Specified.Ref
