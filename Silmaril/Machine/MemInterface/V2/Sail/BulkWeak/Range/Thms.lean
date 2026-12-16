module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Range.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Range

/-! # Updating an ambient range resource without splitting overlapping spans -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg Silmaril.X86.MemoryModel.Tso

variable {V T : Type} {r f w : Heap V} {c : Bulk.Call}

/-- Use the ambient resource domain as the protected set. -/
theorem Owns.covers (own : Owns r c) : Covers (domain r) c :=
  Proofs.covers own

/-- The patched owner agrees with the concrete endpoint and still joins the same frame. -/
theorem Returns.patch {policy : T → Mem → Bulk.Policy} {t : T} {h u : Mem}
    (project : Option Byte → V) (own : Owns r c) (join : Join r f w)
    (start : Agrees r (project ∘ h)) (ret : Returns (domain r) policy t c h u) :
    let v := project ∘ Bulk.paint (c.op.input some) c.dst 0 c.count h
    let r' := patch r c.dst c.count v
    Join r' f (patch w c.dst c.count v) ∧ Owns r' c ∧ Agrees r' (project ∘ u) :=
  Proofs.patch_returns project own join start ret

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak
