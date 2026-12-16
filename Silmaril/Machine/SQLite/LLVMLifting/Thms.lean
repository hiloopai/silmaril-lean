module

public import Silmaril.Machine.SQLite.LLVMLifting.Defs
import Silmaril.Proofs.Machine.SQLite.LLVMLifting.Length

/-! # First-return agreement for sqlite3_str_length -/

public section

namespace Silmaril.Machine.SQLite.LLVMLifting

open Silmaril.SSA.SimpleProfiles
open Silmaril.Machine.Region.X86.SqliteStrLength
open Silmaril.X86

variable {entry final : MState} {obj : Span} {g : Grants} {h : Heap}
variable {W E : Type} (m : Silmaril.SSA.SQLite.CallsABI.Model W E)

theorem SharedLength.data_ready (shared : SharedLength entry obj g h) : DataReady entry :=
  Proofs.Machine.SQLite.LLVMLifting.data_ready shared

/-- Also usable with the ELF loader's image-level CFG bridge. -/
theorem length_of_bridge (shared : SharedLength entry obj g h) (bridge : Bridge entry final) :
    LengthAgrees entry final obj g h m :=
  Proofs.Machine.SQLite.LLVMLifting.agrees m shared bridge

/-- The loaded eleven-byte GCC body reaches a first return, and the LLVM
function has a matching defined observation. -/
theorem length_firstReturn (loaded : Ext.Loaded entry.memory entry.core.rip code)
    (saved : ReturnSlot entry) (shared : SharedLength entry obj g h) :
    ∃ final, FnContract.FirstReturn Open.isa entry final ∧ LengthAgrees entry final obj g h m := by
  obtain ⟨final, ret, bridge⟩ := bridge_exists loaded saved shared.data_ready
  exact ⟨final, ret, length_of_bridge m shared bridge⟩

theorem length_of_firstReturn (loaded : Ext.Loaded entry.memory entry.core.rip code)
    (saved : ReturnSlot entry) (shared : SharedLength entry obj g h)
    (ret : FnContract.FirstReturn Open.isa entry final) :
    LengthAgrees entry final obj g h m :=
  length_of_bridge m shared (bridge_of_firstReturn loaded saved shared.data_ready ret)

end Silmaril.Machine.SQLite.LLVMLifting
