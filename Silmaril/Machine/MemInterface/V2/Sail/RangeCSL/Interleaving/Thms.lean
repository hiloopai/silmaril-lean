module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso V2.X86 V2.X86.Bridge

variable {T : Type} {t : T} {c : Bulk.Call} {h f w : Owned} {s u v : Mem}

theorem trans (a : Same h s u) (b : Same h u v) : Same h s v :=
  Proofs.trans a b

theorem other_call {S : Type} {s u : S} (p : Bulk.Port T S (Option Byte)) (j : Join h f w)
    (o : OwnsCall f c) (run : p.spec t c s = some (.ok c.dst, u)) :
    Same h (p.view s) (p.view u) :=
  Proofs.other_call p j o run

theorem one {i : Nat} {s' u' : Mem} (o : OwnsCall h c) (bound : ∀ x,
    c.op.source = some x → x+c.count ≤ 2^64) (hi : i < c.count)
    (before : Same h s s') (clean : Bulk.SC.iteration t c.dst c.op i s u)
    (other : iteration t c h i s' u') : Same h u u' :=
  Proofs.one o bound hi before clean other

theorem compare_runs (o : OwnsCall h c) (bound : ∀ x,
    c.op.source = some x → x+c.count ≤ 2^64)
    (clean : Bulk.SC.execution t c s u) (other : execution t c h s v) :
    Same h u v :=
  Proofs.compare_runs o bound clean other

theorem include_clean (clean : Bulk.SC.execution t c s u) (tail : Same h u v) :
    execution t c h s v :=
  Proofs.include_clean clean tail

theorem execution_iff (policy : T → Mem → Bulk.Policy) (t : T)
    (ok : Bulk.Allowed (Bulk.SC.checked (policy t s) s) c)
    (o : OwnsCall h c) (hv : Agrees h s) :
    execution t c h s u ↔ Agrees (after some c h) u :=
  Proofs.execution_iff policy t ok o hv

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving
