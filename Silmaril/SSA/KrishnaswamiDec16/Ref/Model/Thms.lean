module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Model.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Model

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Model.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] {B : Type}

/-- An element of a type that is `1 + 1` is one of the two injections. -/
theorem TyDen.cases_of_bool {base : B → Type} {A : Ty B} (h : A = .sum .unit .unit)
    (b : TyDen base A) :
    b = cast (congrArg (TyDen base) h.symm) (Sum.inl PUnit.unit) ∨
      b = cast (congrArg (TyDen base) h.symm) (Sum.inr PUnit.unit) :=
  TyDen.proof_cases_of_bool h b

end Ref

namespace Ref.ModelD16

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : ModelD16 𝔸 S W)

/-- A result of `flip` is one of the two. -/
theorem flip_cases (b : I.ty (S.etrg I.flip.op)) : b = I.sched.l ∨ b = I.sched.r :=
  TyDen.cases_of_bool I.flip.trg b

/-- An argument of `flip` is the one of the scheduler. -/
theorem flip_arg (a : I.ty (S.esrc I.flip.op)) : a = I.sched.ch.arg :=
  TyDen.eq_of_unit I.flip.src a

theorem var_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → (γ : I.env Γ) →
    I.var x (π • γ) = π • I.var x γ :=
  @proof_var_smul 𝔸 _ _ S W _ I π

/-- (M0), for values: the denotation is equivariant. -/
theorem val_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : I.env Γ) → I.val v (π • γ) = π • I.val v γ :=
  @proof_val_smul 𝔸 _ _ S W _ I π

end Ref.ModelD16

end SSA
