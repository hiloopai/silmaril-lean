module

public import Silmaril.SSA.PowersetC1.Rules
import Silmaril.Proofs.SSA.PowersetC1.Finite

/-! # Specialization and soundness for Neel Krishnaswami's finite control rules -/

public section

namespace Silmaril.SSA.PowersetC1.Finite

open _root_.SSA AssertionPowerset

universe u
variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
  {I : Type u} {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {t s : LTm S Γ L P}
  {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)} {Ax : Leaves.{u} C} {G : C.Schemas}

/-- Every finite equation has two independent finite typings (§4.1). -/
theorem endpoints (h : Proof C Ax t s U Q) : Typing C t U Q ∧ Typing C s U Q :=
  Proofs.endpoints h

theorem specialize_typing (h : Typing C t U Q) : ∀ i, C.Typed t (U i) (Q i) :=
  Proofs.specialize_typing h

/-- Specialize a single finite tree at each environment and label input.
Only the signature leaves need to be supplied to the pointwise calculus. -/
theorem specialize_proof
    (ok : ∀ {I Γ L} (a b : Reg S Γ L) (W : Pred C I Γ .reg) R,
      Ax a b W R → fromSchemas C G a b W R)
    (h : Proof C Ax t s U Q) : ∀ i, C.Proves G false t s (U i) (Q i) :=
  Proofs.specialize_proof ok h

theorem sound (cv : C.Valid) (gv : C.Models G)
    (ok : ∀ {I Γ L} (a b : Reg S Γ L) (W : Pred C I Γ .reg) R,
      Ax a b W R → fromSchemas C G a b W R)
    (h : Proof C Ax t s U Q) : ∀ i, C.Equivalent t s (U i) (Q i) :=
  fun i => Spec.proves_sound cv gv (specialize_proof ok h i)

end Silmaril.SSA.PowersetC1.Finite
