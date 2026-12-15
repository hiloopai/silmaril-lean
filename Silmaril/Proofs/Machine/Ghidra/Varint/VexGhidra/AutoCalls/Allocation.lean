module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Flat
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Data
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Select
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Helper
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Scalar

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex AutoVP.PCode
variable (l : Codec.Layout) (ts ks : List Nat)

private theorem alloc
    (k : Code) (ok : valid k) : Works l ts ks k := by
  induction k with
  | nil =>
    intro f t e x vs ht hv
    simp only [AutoCalls.allocate,run,trap_walk]
  | cons i k ih =>
    have ⟨good, ok'⟩ := (validCons i k).mp ok
    specialize ih ok'
    cases i with
    | inr extra =>
      cases extra with
      | rsp => exact rspCase l ts ks k ih
      | loadWord => exact loadWordCase l ts ks k ih
      | declareWord i => exact declareWordCase l ts ks k ih i
      | transfer h => exact transferCase l ts ks k h
      | reject e =>
        intro f t env x vs ht hv
        simp only [AutoCalls.allocate,run,AutoCalls.walk]
    | inl i =>
      cases i with
      | width w => exact widthCase l ts ks k ih w
      | cons => exact consCase l ts ks k ih
      | save i => exact saveCase l ts ks k ih i
      | fetch i => exact fetchCase l ts ks k ih i
      | declare i => exact declareCase l ts ks k ih i
      | read o w => exact readCase l ts ks k ih o w
      | write o => exact writeCase l ts ks k ih o
      | rip pc => exact ripCase l ts ks k ih pc
      | load => exact loadCase l ts ks k ih
      | store => exact storeCase l ts ks k ih
      | cbranch pc => exact branchCase l ts ks k ih pc
      | select => exact selectCase l ts ks k ih
      | helper n w => exact helperCase l ts ks k ih n w
      | alu n => exact aluCase l ts ks k ih n
      | literal w v =>
        intro f t e x vs ht hv
        exact ih _ _ _ _ _ (ht.keep same)
          (.cons (.cons (literalRep _ _ w v good) .nil) (hv.keep same))
      | nil =>
        intro f t e x vs ht hv
        exact ih _ _ _ _ _ (ht.keep same) (.cons .nil (hv.keep same))
      | memory en w =>
        intro f t e x vs ht hv
        have cont := ih _ _ _ _ _ (ht.keep same) (hv.keep same)
        cases en <;> by_cases h : w = 8 <;> simp [AutoCalls.allocate,run,h,cont] <;> rfl
      | _ =>
        intro f t e x vs ht hv
        simp only [AutoCalls.allocate,run,trap_walk]

theorem backend (b : Calls.Block) (s : Calls.Machine) :
    AutoCalls.walk l s.expected (AutoCalls.allocate b.raw.types (code b) [] []) ⟨s.guest,s.memory,[]⟩ =
      run l b.raw.types s.expected (code b) s.guest [] s.memory [] := by
  exact alloc l b.raw.types s.expected _ (codeValid b) ⟨s.guest,s.memory,[]⟩ [] [] [] []
    (fun _ => trivial) .nil

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
