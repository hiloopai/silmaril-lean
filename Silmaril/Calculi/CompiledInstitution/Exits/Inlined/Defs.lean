module

public import Silmaril.Calculi.CompiledInstitution.Exits.Images

/-! Inline a signature link in Neel Krishnaswami's jump computation.
Keep the ordered exit dispatcher of SSABridge. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Inlined

open _root_.SSA (Sig Ctx Reg Tm lty)
open CalculusInstitution (SigMap eq_iff_of_heq)
open Calculi.SSABridge Relational
open Isotope.Morphism.SSAIter (decode envOfBound_agrees decode_eval_iff)

variable {S T : Sig} {Γ K : Ctx S}

def exposeExits {n : Nat} (k : Nat) (t : Iter S n) : Region S :=
  decode k (.let₁ t (repack k n))

theorem record_ty (f : SigMap S T) (K : Ctx S) :
    f.ty (lty K).erase = (lty (f.ctx K)).erase := by
  induction K with
  | nil => rfl
  | cons A _ ih => exact congrArg (fun X => _root_.SSA.Ty.sum X (f.ty A)) ih

def body (f : SigMap S T) (r : Reg S Γ (lty K)) : Tm T .imp (f.ctx Γ) (lty (f.ctx K)).erase :=
  record_ty f K ▸ f.tm r.D

end Silmaril.SSA.CompiledInstitution.Exits.Inlined
