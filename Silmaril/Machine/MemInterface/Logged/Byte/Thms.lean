module

public import Silmaril.Machine.MemInterface.Logged.Byte.Defs
public import Silmaril.Machine.MemInterface.Logged.Thms
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Thms
import Silmaril.Proofs.Machine.MemInterface.Logged.Byte.Bridge

/-! # Byte access policy and finite interleavings of x86 requests -/

public section

namespace Silmaril.Machine.MemInterface.Logged

open V2.X86 V2.X86.Bridge V2.Free
open Silmaril.X86.MemoryModel.Tso (Mem xembed)

namespace Byte

variable {Tid : Type} (t : Tid) (m : Mem) (a : BitVec 64)

/-- Both a successful read and a read abort are admitted by the SC bridge. -/
theorem read_sc :
    let z := mapped.step m (read a)
    scHandler t (read a).val m z.1 z.2 :=
  Proofs.Machine.MemInterface.Logged.Byte.read_sc t m a

/-- The same store reply and successor are admitted exactly when the byte is mapped. -/
theorem write_sc_iff (b : UInt8) :
    let z := mapped.step m (write a b)
    scHandler t (write a b).val m z.1 z.2 ↔ m a.toNat ≠ none :=
  Proofs.Machine.MemInterface.Logged.Byte.write_sc_iff t m a b

end Byte

namespace Interleaving

/-- For this finite request scheduler, every SC path has a TSO path with
the same exchanges and residual trees, and empty buffers at the cuts. -/
theorem sc_to_tso {Tid A : Type} [DecidableEq Tid]
    {x y : (Tid → FreeI x86Interface A) × Mem} {es}
    (path : Trace.Runs (Step (I := x86Interface) scHandler) x es y) :
    Trace.Runs (Step (I := x86Interface) xTsoHandler)
      (x.1, xembed x.2) es (y.1, xembed y.2) :=
  runs_map xembed (fun t c m r m' => sc_to_tso_handler t c m m' r) path

end Interleaving
end Silmaril.Machine.MemInterface.Logged
