module

public import Silmaril.Calculi.CompiledInstitution.Exits.Inlined.Defs
import Silmaril.Proofs.Calculi.CompiledInstitution.Exits.Inlined.Relabel

/-! Direct relabeling of native code agrees with substituting through
the direct-style jump computation and evaluating it in the new model. -/

public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Inlined

open _root_.SSA (Sig Ctx Reg Tm lty)
open CalculusInstitution (SigMap eq_iff_of_heq)
open Calculi.SSABridge Relational
open Isotope.Morphism.SSAIter (decode envOfBound_agrees decode_eval_iff)

variable {S T : Sig} {Γ K : Ctx S}

universe u

theorem record_map (f : SigMap S T) (r : Reg S Γ (lty K)) :
    (recordRegion r).mapInstr (opcode f) = exposeExits (f.ctx K).length (toIter (body f r)) :=
  Proofs.record_map f r

theorem mapped_typed (f : SigMap S T) (r : Reg S Γ (lty K)) :
    ((recordRegion r).mapInstr (opcode f)).HasType
      (context (f.ctx Γ)).toList (context (f.ctx K)).toList ∧
    ((recordRegion r).mapInstr (opcode f)).Scoped (f.ctx K).length (f.ctx Γ).length :=
  Proofs.mapped_typed f r

theorem expose_iff (M : Model.{u} S) (a : Tm S .imp Γ (lty K).erase) (d : M.interp.ctx Γ)
    (l : Nat) (v : Isotope.Value (Atom M.interp)) :
    returns M Γ (exposeExits K.length (toIter a)) d l v ↔
      l < K.length ∧ ∃ y, y ∈ M.interp.interp a d ∧ pack M.interp (lty K).erase y = recordTag l v :=
  Proofs.expose_iff M a d l v

theorem adequate (f : SigMap S T) (M : Model.{u} T) (r t : Reg S Γ (lty K)) :
    returns M (f.ctx Γ) ((recordRegion r).mapInstr (opcode f)) =
      returns M (f.ctx Γ) ((recordRegion t).mapInstr (opcode f)) ↔
        (M.restrict f).interp.interpL r = (M.restrict f).interp.interpL t :=
  Proofs.adequate f M r t

end Silmaril.SSA.CompiledInstitution.Exits.Inlined
