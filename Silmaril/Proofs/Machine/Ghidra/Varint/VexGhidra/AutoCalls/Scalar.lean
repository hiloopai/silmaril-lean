module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Effects
import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Thms

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex AutoVP.PCode
variable (l : Codec.Layout) (ts ks : List Nat)

private theorem operands {n f as vs} (h : All₂ (Rep n f) as vs) :
    Zip (Operand f) as vs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨a.bits,a.read,a.boolean⟩ ih

private theorem follow (ops : List Op) (rest : List Instruction) (f : Frame) :
    match straight l ops f with
    | .error e => AutoCalls.walk l ks (ops.map Sum.inl ++ rest) f = .error (.vex e)
    | .ok (some h) => AutoCalls.walk l ks (ops.map Sum.inl ++ rest) f = AutoCalls.walk l ks rest h
    | .ok none => True := by
  induction ops generalizing f with
  | nil => rfl
  | cons i is ih =>
    simp only [straight,List.map_cons,List.cons_append,AutoCalls.walk]
    cases AutoVP.PCode.step l i f with
    | error => rfl
    | ok a =>
      cases a with
      | stop => trivial
      | advance n h => cases n with
        | zero => exact ih h
        | succ => trivial

theorem aluCase (k : Code) (ih : Works l ts ks k) (n : String) :
    Works l ts ks (.inl (.alu n)::k) := by
  intro f t e x vs ht hv
  cases hv with
  | nil => simp only [AutoCalls.allocate,run,trap_walk]
  | cons args rest =>
    rename_i nodes vals slots values
    let off := 8*k.length
    have spec := scalar_correct l f off n (operands args)
    have chunk := follow l ks (scalarChunk off n nodes)
    simp only [AutoCalls.allocate,run]
    unfold ScalarSpec at spec
    cases hv : evalOp n vals with
    | error err =>
      rw [hv] at spec
      cases hp : probe n nodes with
      | error bad =>
        simp only [scalarChunk,hp] at spec
        change Except.error bad = (Except.error err : Except Fault (Option Frame)) at spec
        cases spec
        unfold probe at hp
        rw [hp,trap_walk]
        rfl
      | ok w =>
        specialize chunk (AutoCalls.allocate ts k t ([AutoCalls.slot k w.1]::slots)) f
        rw [spec] at chunk
        simp only [scalarChunk,hp] at chunk
        unfold probe at hp
        rw [hp]
        exact chunk
    | ok v =>
      rw [hv] at spec
      obtain ⟨z,h,hp,hs,out⟩ := spec
      specialize chunk (AutoCalls.allocate ts k t ([AutoCalls.slot k v.1]::slots)) f
      rw [hs] at chunk
      simp only [scalarChunk,hp] at chunk
      unfold probe at hp
      rw [hp]
      have keep : Keeps (k.length+1) f h := by
        intro i hi
        apply out.other
        unfold off
        omega
      have rep : Rep k.length h (AutoCalls.slot k v.1) v :=
        ⟨rfl,out.result.value,.inr ⟨rfl,Nat.le_refl _⟩,out.result.boolean⟩
      have cont := pushResult l ts ks ih ht rest keep rep
      rw [out.guest,out.caller] at cont
      exact chunk.trans cont

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
