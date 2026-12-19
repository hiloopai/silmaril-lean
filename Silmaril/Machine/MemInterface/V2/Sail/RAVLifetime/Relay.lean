module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayContracts
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayLegacy
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayCurrent
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayData
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayRaw
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayBridge
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelayNames
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.RelaySafety

/-!
# Serial workers on one Sail byte and Neel Krishnaswami’s RAV scheduler

Independent extension of his SSA-v2 handoff. See the
[guide](../../../../../../docs/ssa/guides/sail-serial-workers.md).
-/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay

open Silmaril.X86.MemoryModel.Tso (Byte Execution xembed)
open _root_.SSA (Val Mode)
open _root_.SSA.Nom (Nominal)
open _root_.SSA.RAV (Views RPoolExits RPoolFaults mach)
open SchedulerRA (value)
open LifetimeOwnership
variable {c : Cell} {g m : History} {V : View} {z : Data} {ps : List Job} {ds : List Byte}
    {b d v : Byte} {i a : Nat} {h k : Alloc.Heap} {τ : RAVLifetime.Pool (Val Nat)} {es : List Event}

/-- The one-worker specialization is literally the original designated term. -/
theorem original : program 0 [1] = SSA.Designated.SC.Std.prog1 := rfl

theorem Legacy.original : Legacy.program 0 [1] = SSA.Std.prog1 := rfl

theorem one_worker (c : Cell) (i : Nat) (v : Byte) :
    relay c 0 v [(i, 1)] = transfer c i v := rfl

/-- The result depends on the payloads only. -/
theorem last_eq (b : Byte) (ps : List Job) : last b ps = result b (ps.map Prod.snd) :=
  Proofs.last_eq b ps

/-- Any finite payload list admits fresh worker IDs. The address is fixed. -/
theorem reserve_exists (s : Data) (ha : Fresh s c.addr) (ds : List Byte) :
    ∃ ps : List Job, ps.map Prod.snd = ds ∧ Reserve s c ps :=
  Proofs.reserve_exists s ha ds

/-- Keep every real step, including the empty binder of the store and the join. -/
theorem relay_binders (c : Cell) (b v : Byte) (ps : List Job) :
    binders (relay c b v ps) = {c.addr} :: (ps.flatMap (fun p => [{p.1}, ∅, ∅]) ++ [∅, ∅]) :=
  Proofs.relay_binders c b v ps

/-- Only finishes stutter: one per child and one for main. -/
theorem sizes (c : Cell) (b v : Byte) (ps : List Job) :
    (relay c b v ps).length = 4 * ps.length + 4 ∧
      (binders (relay c b v ps)).length = 3 * ps.length + 3 :=
  Proofs.sizes c b v ps

/-- Every completed block of rounds returns currency to main. -/
theorem parent_current {ps : List Job} (nz : ∀ p ∈ ps, p.1 ≠ 0)
    (go : Execution RAVLifetime.Reply (initial V g) (.alloc 0 c b :: ps.flatMap (round c)) z) :
    Holds g z 0 c.addr (last b ps) :=
  Proofs.parent_current nz go

/-- The waiting parent would fault on a direct load. Join transfers the current part. -/
theorem hand_back {s u : Data} (h : Holds g s 0 c.addr b) (nz : i ≠ 0)
    (go : Execution RAVLifetime.Reply s ((round c (i, d)).take 3) u)
    (join : RAVLifetime.Reply u (.sync 0 (.join i)) z) :
    (SSA.RAV.mach Nat).step ⟨.read, (c.addr, u.view 0)⟩ u.mem = none ∧ z.mem = u.mem ∧
      ∃ p, SSA.SepAlg.Join p g u.mem ∧ (SSA.RAV.erase p).val c.addr = some (value d) ∧
        SSA.RAV.Cur (u.view i) p ∧ SSA.RAV.Cur (z.view 0) p :=
  Proofs.hand_back h nz go join

/-- Consume one transfer in front of an arbitrary suffix, preserving the full data endpoint. -/
theorem round_append (hold : Holds g (initial V m) 0 c.addr b)
    (nz : i ≠ 0) (hi : Fresh (initial V m) i) (es : List Event) :
    Execution RAVLifetime.Reply (initial V m) (round c (i, d) ++ es) z ↔
      ∃ k : Time, V.ts c.addr < k.val ∧
        Execution RAVLifetime.Reply ((initial V m).stamp 0 c.addr d k) es z :=
  Proofs.round_append hold nz hi es

/-- Every final timestamp strictly above the number of workers is possible. -/
theorem relay_iff (ps : List Job) (ha : Fresh (initial V g) c.addr)
    (avail : Available (initial V g) c ps) :
    Execution RAVLifetime.Reply (initial V g) (relay c b v ps) z ↔
      v = last b ps ∧ ∃ w : Time, ps.length < w.val ∧ z = initial (V.set c.addr w) g :=
  Proofs.relay_iff ps ha avail

/-- Recover the requests and the exact exit of every raw run on this binder list. -/
theorem recover (av : Available (initial V g) c ps)
    (raw : Execution Step ((target b (ps.map Prod.snd), Views.init V), g)
      (binders (relay c b (last b ps) ps)) ((τ, z.views), z.mem)) :
    Runs (target b (ps.map Prod.snd)) (initial V g) (relay c b (last b ps) ps) τ z ∧
      τ.Done (value (last b ps)) :=
  Proofs.recover av raw

/-- RAV alone needs freshness at each fork. IDs of joined workers can repeat. -/
theorem raw_iff (ha : Fresh (initial V g) c.addr) (av : Available (initial V g) c ps) :
    (∃ τ, Execution Step ((target b (ps.map Prod.snd), Views.init V), g)
      (binders (relay c b (last b ps) ps)) ((τ, z.views), z.mem)) ↔
      ∃ w : Time, ps.length < w.val ∧ z = initial (V.set c.addr w) g :=
  Proofs.raw_iff ha av

/-- No continuous Sail offer path for any program has the same binders if a worker ID repeats. -/
theorem distinct_of_binders {X : Type} [Nominal Nat X] {q r : Cut X} {es : List Event}
    (o : Execution (Offer 0) q es r) (eq : binders es = binders (relay c b v ps)) :
    (ps.map Prod.fst).Nodup :=
  Proofs.distinct_of_binders o eq

/-- Among locally fresh workers, distinctness is necessary and sufficient for a Sail match. -/
theorem admits_iff_distinct (ok : Handoff.Compatible (SSA.RAV.erase g) h a)
    (ha : Fresh (initial V g) a) (av : Available (initial V g) ⟨a, h.table.next⟩ ps) (b : Byte) :
    (∃ es k, binders es = binders (relay ⟨a, h.table.next⟩ b (last b ps) ps) ∧
      Checked b (ps.map Prod.snd) g h es k) ↔ (ps.map Prod.fst).Nodup :=
  Proofs.admits_iff_distinct ok ha av b

/-- Match an arbitrary Sail reply and exact heap to a raw exit at any possible clock. -/
theorem correspondence {k : Alloc.Heap} (ok : Handoff.Compatible (SSA.RAV.erase g) h a)
    (ns : Reserve (initial V g) ⟨a, h.table.next⟩ ps) (w : Nat) (gt : ps.length < w) :
    Checked b (ps.map Prod.snd) g h (relay ⟨a, h.table.next⟩ b v ps) k ↔
      k = Handoff.result h ∧ ∃ τ,
        Execution Step ((target b (ps.map Prod.snd), SSA.RAV.Views.init V), g)
          (binders (relay ⟨a, h.table.next⟩ b v ps)) ((τ, SSA.RAV.Views.init (V.set a w)), g) ∧
        τ.Done (SchedulerRA.value v) :=
  Proofs.correspondence ok ns w gt

section Comparison
variable (ok : Handoff.Compatible (SSA.RAV.erase g) h a)
    (ns : Reserve (initial V g) ⟨a, h.table.next⟩ ps)
include ok ns

/-- Preserve the given raw endpoint, both returned values and the exact allocator result. -/
theorem raw_iff_coupled :
    Execution Step ((target b (ps.map Prod.snd), Views.init V), g)
      (binders (relay ⟨a, h.table.next⟩ b (last b ps) ps)) ((τ, z.views), z.mem) ↔
    ∃ q, Coupled (entry b (ps.map Prod.snd) g h) h (target b (ps.map Prod.snd)) (initial V g)
      (relay ⟨a, h.table.next⟩ b (last b ps) ps) q (Handoff.result h) τ z ∧
      q.site.pool.Done (value (last b ps)) ∧ τ.Done (value (last b ps)) :=
  Proofs.raw_iff_coupled ok ns

/-- Both programs really run on any compatible layout and continuous reserve. -/
theorem complete (b : Byte) :
    ∃ q τ z, Coupled (entry b (ps.map Prod.snd) g h) h (target b (ps.map Prod.snd)) (initial V g)
      (relay ⟨a, h.table.next⟩ b (last b ps) ps) q (Handoff.result h) τ z ∧
      q.site.pool.Done (value (last b ps)) ∧ τ.Done (value (last b ps)) :=
  Proofs.complete ok ns b

/-- Lift or project any given raw prefix, including a cut just before or after a finish. -/
theorem prefix_iff_coupled (pre : es <+: relay ⟨a, h.table.next⟩ b (last b ps) ps) :
    Execution Step ((target b (ps.map Prod.snd), Views.init V), g) (binders es) ((τ, z.views), z.mem) ↔
    ∃ q k, Coupled (entry b (ps.map Prod.snd) g h) h (target b (ps.map Prod.snd))
      (initial V g) es q k τ z :=
  Proofs.prefix_iff_coupled ok ns pre

/-- Preserve the given allocator endpoint at any cut of the successful word. -/
theorem checked_prefix (pre : es <+: relay ⟨a, h.table.next⟩ b (last b ps) ps) :
    Checked b (ps.map Prod.snd) g h es k ↔
    ∃ q τ z, Coupled (entry b (ps.map Prod.snd) g h) h (target b (ps.map Prod.snd))
      (initial V g) es q k τ z :=
  Proofs.checked_prefix ok ns pre

/-- Check an arbitrary proposed load reply and the entire resulting heap. -/
theorem checked_iff (v : Byte) :
    Checked b (ps.map Prod.snd) g h (relay ⟨a, h.table.next⟩ b v ps) k ↔
      v = last b ps ∧ k = Handoff.result h :=
  Proofs.checked_iff ok ns v

end Comparison

open RaceUB
/-- Synchronized Sail RA for any offered word from the typed entry. -/
theorem backing_iff (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    (∃ q s, Execution (Offer 0) (entry b ds g h) es q ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial h.bytes)) (es.map Event.action) s ∧
      k = q.ledger.heap (RA.finalMem s.bytes)) ↔ Checked b ds g h es k :=
  Proofs.backing_iff eq

/-- FIFO with drained endpoints and lifetime boundaries. The ledger masks retired bytes. -/
theorem drained_iff (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    (∃ q n, Execution (Offer 0) (entry b ds g h) es q ∧
      Execution Buffered (xembed h.bytes) es (xembed n) ∧ k = q.ledger.heap n) ↔
    Checked b ds g h es k :=
  Proofs.drained_iff eq

open SSA.NativeRunContracts
open SSA.Designated.SC.Std (thr specs ax)
open SSA.Vff77e904.SC.Std (eff)
open SSA.V029ee33c.Ref (CDerOn CRule)

/-- The legacy derivation supplies the certificate used for both backing-memory comparisons. -/
theorem Legacy.derived (μ : Mode) (b : Byte) (ds : List Byte) :
    SSA.Ref.CDerOn (SSA.Std.specs Nat) (SSA.Std.eff Nat) (SSA.Std.ax Nat) SSA.Ref.CRule.NoEqEffect
      (Legacy.judgment μ b ds) :=
  Proofs.Old.derived μ b ds

/-- The designated derivation works in both modes without the equation-effect rule. -/
theorem derived (μ : Mode) (b : Byte) (ds : List Byte) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (judgment μ b ds) :=
  Proofs.Current.derived μ b ds

/-- The closed program satisfies the native safety and effect contract. -/
theorem native (μ : Mode) (b : Byte) (ds : List Byte) :
    (validContract (sc (thr Nat)) (Relay.judgment μ b ds)).Valid :=
  Proofs.native μ b ds

/-- No dispatcher, frame currency or Sail layout premise. -/
theorem no_faults (b : Byte) (ds : List Byte) (V : View) (g : History) :
    ¬ RPoolFaults (mach Nat) (target b ds, Views.init V) g :=
  Proofs.no_faults b ds V g

/-- Every raw scheduler exit has the specified numeric result, without fixing the binders. -/
theorem returns {B : Finset Nat} {x : Val Nat}
    (go : RPoolExits (mach Nat) (target b ds, Views.init V) g B x m) :
    x = SchedulerRA.value (result b ds) :=
  Proofs.returns go

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay
