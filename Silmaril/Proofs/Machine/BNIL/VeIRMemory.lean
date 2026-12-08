module

public import Silmaril.Machine.BNIL.VeIR

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

local instance : LawfulBEq Buffer where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp_all [BEq.beq, instBEqBuffer.beq]
  rfl := by
    intro a
    cases a <;> simp [BEq.beq, instBEqBuffer.beq]

/-- A concrete backing cell. Both initialized and unwritten cells retain
    their allocation identity and element type. -/
def backingCell (s : VeIRCore.State) (buffer : Buffer) (index : Nat) : Option UInt64 :=
  s.memory[buffer]?.bind fun alloc => alloc.cells[index]?

/-- For an allocation-backed pointer with an in-bounds element index, a load
    returns the cell's exact value when initialized and otherwise reports UB. -/
theorem veir_load_backingCell (s : VeIRCore.State) (ref : Ref) (elem : Element)
    (buffer : Buffer) (index : Nat) (alloc : Allocation)
    (ptr : s.pointer ref = .ok ⟨buffer, (index : Int)⟩)
    (mem : s.memory[buffer]? = some alloc) (ty : alloc.elem = elem) (bound : index < alloc.size) :
    evalOp s (.load elem ref) =
      match backingCell s buffer index with
      | some value => .ok (.int elem.width value, s)
      | none => .error "LLVM UB: uninitialized allocation element" := by
  have access : checkedAccess s ⟨buffer, (index : Int)⟩ elem = .ok alloc := by
    simp [checkedAccess, allocation, mem, ty, bound, bind, Except.bind, pure, Except.pure]
  simp [evalOp, ptr, access, backingCell, mem, bind, Except.bind, pure, Except.pure]
  cases alloc.cells[index]? <;> rfl

/-- A successful store to a defined cell updates precisely that cell and
    leaves all SSA bindings intact. This also covers writes that initialize
    an unwritten cell. -/
theorem veir_store_backingCell (s : VeIRCore.State) (ref value : Ref) (elem : Element)
    (buffer : Buffer) (index : Nat) (alloc : Allocation) (word : UInt64)
    (read : s.integer elem.width value = .ok word)
    (ptr : s.pointer ref = .ok ⟨buffer, (index : Int)⟩)
    (mem : s.memory[buffer]? = some alloc) (ty : alloc.elem = elem) (bound : index < alloc.size) :
    ∃ next, execInstruction s (.store elem value ref) = .ok next ∧ next.values = s.values ∧
      ∀ b i, backingCell next b i = if b = buffer ∧ i = index then some word else backingCell s b i := by
  refine ⟨{s with memory := s.memory.insert buffer {alloc with cells := alloc.cells.insert index word}}, ?_, rfl, ?_⟩
  · simp [execInstruction, read, ptr, checkedAccess, allocation, mem, ty, bound, bind, Except.bind, pure, Except.pure]
  · intro b i
    by_cases sameBuffer : b = buffer
    · subst b
      by_cases sameIndex : i = index
      · subst i
        simp [backingCell]
      · simp [backingCell, mem, sameIndex, Ne.symm sameIndex, Std.HashMap.getElem?_insert]
    · simp [backingCell, sameBuffer, Ne.symm sameBuffer, Std.HashMap.getElem?_insert]

private theorem signed_index (word : UInt64) (fits : word.toNat < 2^63) : word.toInt64.toInt = (word.toNat : Int) := by
  have eq : (UInt64.ofNat word.toNat).toInt64 = Int64.ofNat word.toNat := rfl
  rw [UInt64.ofNat_toNat] at eq
  exact eq ▸ Int64.toInt_ofNat_of_lt fits

/-- Dynamic GEP preserves the allocation tag and adds the nonnegative i64
    index used by the emitter. Range validation for the subsequent access
    remains a separate obligation. -/
theorem veir_gep_backingCell (s : VeIRCore.State) (elem : Element) (ptr idx : Ref)
    (buffer : Buffer) (base : Nat) (index : UInt64) (alloc : Allocation)
    (resolved : s.pointer ptr = .ok ⟨buffer, (base : Int)⟩)
    (read : s.integer w64 idx = .ok index) (fits : index.toNat < 2^63)
    (backed : s.memory[buffer]? = some alloc) (kind : alloc.elem = elem) :
    evalOp s (.gepDyn elem ptr idx) = .ok (.ptr ⟨buffer, (base + index.toNat : Nat)⟩, s) := by
  simp [evalOp, resolved, read, signed_index index fits, allocation, backed, kind,
    bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Machine.BNIL.VeIRSound
