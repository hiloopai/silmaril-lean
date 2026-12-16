module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeCSL

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg

variable {V T S : Type} {h f w : Heap V} {c : Bulk.Call} {d a n : Nat}
variable (fresh : BitVec 8 → V)

theorem owns_join (j : Join h f w) (o : OwnsCall h c) : OwnsCall w c :=
  Proofs.owns_join j o

theorem view_agrees (v : V) (h : Heap V) : Agrees h (view v h) :=
  Proofs.view_agrees v h

theorem written_eq (o : OwnsCall h c) {u : Nat → V} (hv : Agrees h u)
    {x : Nat} (hx : In c.dst c.count x) :
    written fresh c h x = (c.op.input fresh).get u (x - c.dst) :=
  Proofs.written_eq fresh o hv hx

theorem after_frame (j : Join h f w) (o : OwnsCall h c) :
    Join (after fresh c h) f (after fresh c w) :=
  Proofs.after_frame fresh j o

theorem after_agrees (o : OwnsCall h c) {u : Nat → V} (hv : Agrees h u) :
    Agrees (after fresh c h) (Bulk.paint (c.op.input fresh) c.dst 0 c.count u) :=
  Proofs.after_agrees fresh o hv

theorem after_empty (op : Bulk.Op) (d : Nat) (h : Heap V) :
    after fresh ⟨d, op, 0⟩ h = h :=
  Proofs.after_empty fresh op d h

theorem after_commute (j : Join h f w) (o : OwnsCall h c) {b : Bulk.Call} (k : OwnsCall f b) :
    after fresh b (after fresh c w) = after fresh c (after fresh b w) :=
  Proofs.after_commute fresh j o k

theorem port_rule (p : Bulk.Port T S V) (t : T) (s : S)
    (ok : Bulk.Allowed (p.policy t s) c) (o : OwnsCall h c) (j : Join h f w)
    (hv : Agrees w (p.view s)) :
    p.spec t c s = some (.ok c.dst, endpoint p c s) ∧
    p.loop t c s = some (.ok c.dst, endpoint p c s) ∧
    Join (after p.fresh c h) f (after p.fresh c w) ∧
    Agrees (after p.fresh c w) (p.view (endpoint p c s)) :=
  Proofs.port_rule p t s ok o j hv

theorem memset (d n : Nat) (v : Int) (old : Nat → V) :
    OwnsCall (slice whole d n old) ⟨d, .memset v, n⟩ ∧
    after fresh ⟨d, .memset v, n⟩ (slice whole d n old) =
      slice whole d n (fun _ => fresh (BitVec.ofInt 8 v)) :=
  Proofs.memset fresh d n v old

theorem memcpy {q : Share} {old src : Nat → V}
    (j : Join (slice whole d n old) (slice q a n src) h) :
    Bulk.disjoint d a n = true ∧ OwnsCall h ⟨d, .memcpy a, n⟩ ∧
    Join (slice whole d n (fun x => src (a + (x-d)))) (slice q a n src)
      (after fresh ⟨d, .memcpy a, n⟩ h) :=
  Proofs.memcpy fresh j

theorem memmove (lo len : Nat) (old : Nat → V)
    (hd : lo ≤ d ∧ d+n ≤ lo+len) (hs : lo ≤ a ∧ a+n ≤ lo+len) :
    OwnsCall (slice whole lo len old) ⟨d, .memmove a, n⟩ ∧
    after fresh ⟨d, .memmove a, n⟩ (slice whole lo len old) =
      slice whole lo len (fun x => if In d n x then old (a + (x-d)) else old x) :=
  Proofs.memmove fresh lo len old hd hs

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL
