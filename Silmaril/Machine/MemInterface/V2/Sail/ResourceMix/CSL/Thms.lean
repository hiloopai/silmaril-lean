module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ResourceMix.CSL

/-! # Framed safety and concrete execution of a ticketed bulk call -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL

open Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.RangeCSL (Agrees)
open _root_.SSA.SepAlg (Join emp)

variable {T L : Type} {m : Bulk.Mask} {g : Guard T L} {t : T} {c : (bulkAPI m).Cmd}
    {s u : Alloc.Heap × L} {h f w : Shares}

/-- Partial correctness in the existing concurrent separation logic, with
its frame, sequencing and fork/join rules. The bank freezes metadata. -/
theorem triple (a : allowed g t c s) (o : RangeCSL.OwnsCall h c.2.val) :
    (process g t c).Triple (bank s) {h} (fun _ => {post c h}) :=
  Proofs.triple a o

/-- Any agreeing, compatible frame admits the actual step. The directional
loop returns the same state and the frame agrees even after the update. -/
theorem realized (a : allowed g t c s) (o : RangeCSL.OwnsCall h c.2.val)
    (j : Join h f w) (hv : Agrees w s.1.bytes) :
    let u := RangeCSL.endpoint (port g c.1) c.2.val s
    (process g t c).step false s w true u (post c w) ∧
    (port g c.1).loop t c.2.val s = some (.ok c.2.val.dst, u) ∧
    Join (post c h) f (post c w) ∧ Agrees (post c w) u.1.bytes :=
  Proofs.realized a o j hv

/-- The SSA term observes success iff the process advances. No pointer,
lifetime, nonalias or ownership guard is presumed open. -/
theorem ssa_iff {B : Interface.{0, 0}} {G : Type} (p : Alloc.Policy)
    (locks : Control.Handler B T G (Alloc.Heap × L))
    (hv : Agrees w s.1.bytes) (o : RangeCSL.OwnsCall w c.2.val) :
    Dialect.runs (realize.obj (withBulk p g locks m))
      (Dialect.compile (Γ := []) [letter t c]) PUnit.unit s u ↔
      (process g t c).step false s w true u (post c w) :=
  Proofs.ssa_iff p locks hv o

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL
