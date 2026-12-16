module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Flat
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Frontend

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs

variable (l : Codec.Layout)

theorem block (b : Calls.Block) (s : Calls.Machine)
    (backend : walk l s.expected (allocate b.raw.types (code b) [] []) ⟨s.guest,s.memory,[]⟩ =
      run l b.raw.types s.expected (code b) s.guest [] s.memory []) :
    step l (compile b) s = Calls.step l b s := by
  simp only [step,compile,Calls.step]
  by_cases h : (b.raw.ipOffset == Vex.offRIP) = true
  · simp only [h,ite_true,backend,frontend]
    rfl
  · simp only [ite_eq_right h,walk]
    split <;> rfl

theorem program (bs : List Calls.Block)
    (correct : ∀ b s, step l (compile b) s = Calls.step l b s) :
    execute l (toPCode bs) = Calls.execute l bs := by
  unfold execute Calls.execute toPCode
  congr 1
  funext pc s
  unfold Calls.lookup
  rw [List.filter_map]
  have address (b : Calls.Block) : (compile b).address = b.raw.address := rfl
  simp only [Function.comp_def,address]
  cases bs.filter (fun b => b.raw.address == pc) with
  | nil => rfl
  | cons b rest =>
    cases rest with
    | nil => exact correct b s
    | cons => rfl

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
