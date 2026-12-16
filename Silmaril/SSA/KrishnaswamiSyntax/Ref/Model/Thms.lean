module

public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Model.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Ref.Model

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Model.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom

namespace Ref.Interpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : Interpretation 𝔸 S W)

/-- (M0), for values: the denotation is equivariant. -/
theorem val_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : I.env Γ) → I.val v (π • γ) = π • I.val v γ :=
  @proof_val_smul 𝔸 _ _ S W _ I π

end Ref.Interpretation

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : Model 𝔸 S W)

/-- A result of `flip` is one of the two. -/
theorem flip_cases (b : I.ty (S.etrg I.flip.op)) : b = I.sched.l ∨ b = I.sched.r :=
  TyDen.cases_of_bool I.flip.trg b

/-- An argument of `flip` is the one of the scheduler. -/
theorem flip_arg (a : I.ty (S.esrc I.flip.op)) : a = I.sched.ch.arg :=
  TyDen.eq_of_unit I.flip.src a

end Ref.Model

end SSA.Interpreted
