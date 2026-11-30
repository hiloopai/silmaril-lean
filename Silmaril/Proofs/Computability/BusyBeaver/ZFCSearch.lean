module

public import Silmaril.Computability.BusyBeaver.ZFC.Defs
import all Silmaril.Computability.BusyBeaver.ZFC.Defs
public import Silmaril.Computability.BusyBeaver.Uniform.Thms
public import Mathlib.Computability.PartrecCode

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC

open Silmaril.Logic.Halting.ZFC
open Silmaril.Computability.BusyBeaver (Program TableCode)
open Silmaril.Computability.BusyBeaver.ZFC

theorem refutationSearch_dom (input : Nat) : (refutationSearch input).Dom ↔ Provable .bot := by
  rw [← halts_iff_inconsistent Certificates.Godel.coding, halts_iff_checked,
    refutationSearch, Nat.rfind_dom]
  exact ⟨fun ⟨code, h, _⟩ => ⟨code, (Part.mem_some_iff.mp h).symm⟩,
    fun ⟨code, h⟩ => ⟨code, Part.mem_some_iff.mpr h.symm, fun {_} _ => Part.some_dom _⟩⟩

theorem refutationSearch_partrec (effective : Computable Certificates.Godel.coding.check) :
    Partrec refutationSearch :=
  Partrec.rfind (effective.comp Computable.snd).partrec.to₂

theorem exists_blankStart_of_computable_check
    (effective : Computable Certificates.Godel.coding.check) :
    ∃ p : Program, p.machine.haltTime.Dom ↔ Provable .bot := by
  obtain ⟨code, eval_code⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (refutationSearch_partrec effective))
  obtain ⟨compile, _, correct⟩ := TableCode.uniform_halting_reduction
  refine ⟨(compile (code, 0)).decode, (correct (code, 0)).symm.trans ?_⟩
  change (code.eval 0).Dom ↔ Provable .bot
  rw [eval_code]
  exact refutationSearch_dom 0

end Silmaril.Proofs.Computability.BusyBeaver.ZFC
