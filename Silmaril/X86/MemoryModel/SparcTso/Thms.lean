module

public import Silmaril.Semantics.SparcTso.Buffered.Thms
public import Silmaril.X86.MemoryModel.Tso.Defs

/-!
# SPARC TSO buffers and the word-granular FIFO TSO model

Store forwarding shared by the bridge between the Kavanagh–Brookes buffered pomset
semantics (`Silmaril.Semantics.SparcTso.Buffered`) and the word-granular FIFO
store-buffer model `Silmaril.Memory.TSO` re-exported by
`Silmaril.X86.MemoryModel.Tso`. Both represent a write buffer as an oldest-first
`List (Loc × Val)`, and the paper's `β(L)` is that model's store-forwarding lookup.
The bridge itself is `Silmaril.X86.MemoryModel.SparcTsoFifo`.
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTso

open Silmaril.Semantics.SparcTso

universe u

/-- `β(L)(a)` is the FIFO model's store-forwarding lookup `readBuffer a L`. -/
theorem lookup_eq_readBuffer {Addr Val : Type u} [DecidableEq Addr] (L : Buf Addr Val)
    (a : Addr) : L.lookup a = Silmaril.Memory.TSO.readBuffer a L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
      obtain ⟨b, v⟩ := p
      rw [show (b, v) :: L = [(b, v)] ++ L from rfl, Buf.lookup_append, ih]
      by_cases h : b = a
      · simp [Silmaril.Memory.TSO.readBuffer, Buf.lookup, h]
      · simp [Silmaril.Memory.TSO.readBuffer, Buf.lookup, h, Ne.symm h]

end Silmaril.X86.MemoryModel.SparcTso
