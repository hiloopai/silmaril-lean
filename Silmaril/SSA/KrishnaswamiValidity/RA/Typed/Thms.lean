module

public import Silmaril.SSA.KrishnaswamiValidity.RA.Typed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.RA.Typed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

variable {𝓔 : Graded.CEffAlg T}

/-- The safety clause of a judgement holds in the RA model exactly if it holds in the SC model. -/
theorem Graded.CJudg.rSafe_iff (j : Graded.CJudg T 𝓔) : Graded.CJudg.RSafe R j ↔ j.Safe :=
  Graded.CJudg.proof_rSafe_iff R j

/-- A judgement that has its meaning in the SC model is valid in the RA model. -/
theorem Graded.CJudg.Sem.rSafe {E : Bool → EqSemD16 T} {Es : EffSemD16 I} {j : Graded.CJudg T 𝓔}
    (h : j.Sem E Es) : Graded.CJudg.RSafe R j :=
  (Graded.CJudg.rSafe_iff R j).2 h.valid.1

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

/-- A judgement of the standard model that has its meaning is valid for the RA machine with the
ghost step, `overT 𝔸`. -/
theorem Graded.rSafe_overT {𝓔 : Graded.CEffAlg (Std.thrD16 𝔸)} {E : Bool → EqSemD16 (Std.thrD16 𝔸)}
    {Es : EffSemD16 (Std.modelD16 𝔸)} {j : Graded.CJudg (Std.thrD16 𝔸) 𝓔} (h : j.Sem E Es) :
    Graded.CJudg.RSafe (overT 𝔸) j :=
  h.rSafe (overT 𝔸)

end RAV

end SSA
