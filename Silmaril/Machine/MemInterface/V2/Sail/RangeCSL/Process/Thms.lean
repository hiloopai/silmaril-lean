module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeCSL.Process

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg

variable {V S T U : Type} {c : Bulk.Call} {h f w : Heap V}

theorem triple (fresh : BitVec 8 → V) {p : Bulk.Policy} (ok : Bulk.Allowed p c)
    (o : OwnsCall h c) (bank : S → Set (Heap V)) :
    (call fresh p c).Triple bank {h} (fun r => {v | r = .ok c.dst ∧ v = after fresh c h}) :=
  Proofs.triple fresh ok o bank

theorem step_iff (p : Bulk.Port T U V) (t : T) (u : U) (s : S) (o : OwnsCall h c)
    (j : Join h f w) (hv : Agrees w (p.view u)) (w' : Heap V) :
    (call p.fresh (p.policy t u) c).step false s w true s w' ↔
      ∃ z, p.spec t c u = some (.ok c.dst, z) ∧
        Join (after p.fresh c h) f w' ∧ Agrees w' (p.view z) :=
  Proofs.step_iff p t u s o j hv w'

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process
