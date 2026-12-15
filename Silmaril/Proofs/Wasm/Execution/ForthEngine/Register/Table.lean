module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.State

/-! # The prefix of slots already initialized -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
open Core

variable {H : Type} {s : Store H} {mi : ModuleInst} {n i a : Nat} {b : Bool}

def partialTable (mi : ModuleInst) (n : Nat) (b : Bool) (k : Nat) : TableInst :=
  { contents mi n b with refs :=
    (contents mi n true).refs.take k ++ (contents mi n b).refs.drop k }

theorem initial : partialTable mi n b 0 = contents mi n b := by simp [partialTable]

theorem finalTable (h : Rep s mi n b) : partialTable mi n b n = contents mi n true := by
  have len := count (b := true) h.imports
  simp only [partialTable, List.take_of_length_le len.le, List.drop_of_length_le h.count.le, List.append_nil]
  rfl

theorem partialLength (h : Rep s mi n b) : (partialTable mi n b i).refs.length = n := by
  simp only [partialTable, List.length_append, List.length_take, List.length_drop, h.count, count h.imports]
  omega

private theorem advance {old new : List Ref} {r : Ref} (oldLen : i < old.length)
    (newAt : new[i]? = some r) :
    (new.take i ++ old.drop i).set i r = new.take (i + 1) ++ old.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp newAt
  have len : (new.take i).length = i := by simp [hi.le]
  rw [List.set_append_right _ _ len.le, len, Nat.sub_self, List.drop_eq_getElem_cons oldLen,
    List.take_succ_eq_append_getElem hi, List.append_assoc]
  rfl

theorem partialStep (h : Rep s mi n b) (hi : i < n) (ha : mi.funcs[i]? = some a) :
    { partialTable mi n b i with refs := (partialTable mi n b i).refs.set i (.func a) } =
      partialTable mi n b (i + 1) := by
  have oldLen : i < (contents mi n b).refs.length := by rw [h.count]; exact hi
  exact congrArg (TableInst.mk (contents mi n b).type) (advance oldLen (slot (b := true) hi ha))

theorem provider_idx (hi : i < 2 ^ 32) : (provider i).toNat = i := Nat.mod_eq_of_lt hi

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
