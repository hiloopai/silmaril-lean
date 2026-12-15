module

public import Silmaril.Machine.SQLite.LLVMLifting.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.LLVMLifting

open Silmaril.SSA.SQLite.LLVMLifting
open Silmaril.SSA.SimpleProfiles
open Silmaril.Machine.Region.X86.SqliteStrLength
open Silmaril.Machine.SQLite.LLVMLifting
open Silmaril.X86

private theorem bytes_eq (bs : List UInt8) :
    Ext.leValue (bs.map UInt8.toBitVec) = KBytes.leVal bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, Ext.leValue, KBytes.leVal, ih]; rfl

variable {entry final : MState} {obj : Span} {g : Grants} {h : Heap}

private theorem read_eq (shared : SharedLength entry obj g h) (nonnull : pointer entry ≠ 0#64) :
    ∃ v, field entry.memory (pointer entry) = some v ∧
      v.setWidth 32 = load h .i32 ((pointer entry).toNat + 24) := by
  obtain ⟨ok, _, same⟩ := shared nonnull
  have address : (pointer entry + 0x18).toNat = (pointer entry).toNat + 24 := gep_address ok.1
  refine ⟨BitVec.ofNat 64 (KBytes.leVal (bytes h (window .i32 (pointer entry) 24))), ?_, ?_⟩
  · rw [field, Ext.loadN, address, same, Option.map_some, bytes_eq]
  · rw [BitVec.setWidth_ofNat_of_le (by decide)]
    rfl

theorem data_ready (shared : SharedLength entry obj g h) : DataReady entry := by
  intro nonnull
  obtain ⟨v, read, _⟩ := read_eq shared nonnull
  exact ⟨v, read⟩

open Silmaril.SSA.LambdaRTL in
theorem agrees {W E : Type} (m : Silmaril.SSA.SQLite.CallsABI.Model W E)
    (shared : SharedLength entry obj g h) (bridge : Bridge entry final) :
    LengthAgrees entry final obj g h m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, result, mem⟩ := bridge
  have ir := Examples.length_eval obj obj g h m (pointer entry) (fun hp => (shared hp).1)
  by_cases null : pointer entry = 0#64
  · simp [CFG.run, graph, CFG.Body.exec, CFG.Term.exec, CFG.jump, model, Op.eval, Val.eval,
      entryStore, upd, obs, null] at result
    refine ⟨0#32, ?_, result.symm, mem⟩
    rw [ir, null, length_null]
  · obtain ⟨v, read, bits⟩ := read_eq shared null
    simp [CFG.run, graph, CFG.Body.exec, CFG.Term.exec, CFG.jump, model, Op.eval, Val.eval,
      entryStore, upd, obs, null, read] at result
    refine ⟨v.setWidth 32, ?_, result.symm, mem⟩
    erw [ir, length_nonnull g h _ null, ite_eq_left (shared null).2.1, bits]
    rfl

end Silmaril.Proofs.Machine.SQLite.LLVMLifting
