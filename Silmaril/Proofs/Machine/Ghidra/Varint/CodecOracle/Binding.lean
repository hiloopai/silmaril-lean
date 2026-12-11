module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Defs

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs

variable {code : List Nat} {pc : Nat} {rows : List Row} {c : Short.Call} {s : Codec.State}

public theorem row_identity (ok : checks code pc rows) {r : Row} (hr : r ∈ rows) :
    r.window = (code.drop r.pc).take 15 ∧ r.fetch = (code.drop r.pc).take r.fetch.length := by
  induction rows generalizing pc with
  | nil => contradiction
  | cons a rest ih =>
    simp only [checks, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hr with rfl | tail
    · have bytes := ok.1.2
      simp only [rowBytes, Bool.and_eq_true, beq_iff_eq] at bytes
      exact ⟨bytes.1.2.symm, bytes.2.symm⟩
    · by_cases halt : a.ret
      · simp [halt] at ok
        simp [ok.2.1] at tail
      · simp [halt] at ok
        exact ih ok.2.2 tail

public theorem bound_to_rows {r : UInt64 × Codec.State} (ran : invokeOn code c s = some r) :
    hexBytes hexText.toList = some code ∧ ∃ pc p lane,
      select c s = some (pc, p, lane) ∧ checks code pc p.rows := by
  unfold invokeOn at ran
  rcases sel : select c s with _ | ⟨pc, p, lane⟩
  · simp [sel] at ran
  · have valid : (code == snapshotBytes && s.base == 0 && checks code pc p.rows) = true := by
      by_cases good : (code == snapshotBytes && s.base == 0 && checks code pc p.rows) = true
      · exact good
      · simp only [sel, retire, guard, good, bind, Option.bind_some] at ran
        contradiction
    simp only [Bool.and_eq_true, beq_iff_eq] at valid
    exact ⟨parsed_fixture.trans (congrArg some valid.1.1.symm), pc, p, lane, rfl, valid.2⟩

public theorem changed_image (bad : code ≠ image) : invokeOn code c s = none := by
  cases ran : invokeOn code c s with
  | none => rfl
  | some r =>
    have same := Option.some.inj ((bound_to_rows ran).1.symm.trans parsed_fixture)
    exact (bad (same.trans image_eq.symm)).elim

end Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs
