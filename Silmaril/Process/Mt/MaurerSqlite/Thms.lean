module

public import Silmaril.Process.Mt.MaurerSqlite.Defs
public import Silmaril.Process.Mt.MaurerPGA.Thms
public import Silmaril.Process.Mt.Csl.Proc.Thms
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Protocol
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Safety
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Csl
import Silmaril.Proofs.Process.Mt.MaurerSqlite.Buffered

@[expose] public section

namespace Silmaril.Process.Mt.MaurerSqlite

open Silmaril.Process.Mt.MaurerPGA
open Silmaril.Process.Mt.Csl Silmaril.Process.Mt.Csl.Proc

variable {p : Layout} {locks : Mutexes} {n : Nat} {m₀ : Memory} {C : Config}

/-- The PGA cursor implements the corresponding process outcome, including
the closed guard branch and the atomic library cut. -/
theorem phase_step (p : Layout) (locks : Mutexes) (t : Nat) (m : Memory) (g : Unit)
    (phase : Phase) (regs : Registers) (o : UOut ThreadState Unit) :
    (isa size Unit).step t (atPhase p locks phase regs) m g o ↔ phaseOut p locks t m phase regs o :=
  Proofs.Process.Mt.MaurerSqlite.phase_step p locks t m g phase regs o

/-- The body runs with an open connection and returns an open, valid connection.
The config handle and the mapping metadata are preserved. -/
theorem body_properties {t : Nat} {r : Registers} {m m' : Memory} {reply : Bool}
    (h : dbBody.effect t (atPhase p locks .body r) m m' () () reply) :
    DbOpen p m ∧ DbOpen p m' ∧ DbSafe p m' ∧
      m.WritesWithin m' (fun w => ¬ configAddresses p w) :=
  Proofs.Process.Mt.MaurerSqlite.body_properties h

theorem mutex_null (call : Prim.Std) :
    mutexCall call 0 = .local (.regs id (fun _ => true)) := by simp [mutexCall]

theorem mutex_nonnull (call : Prim.Std) {mutex : X86.Word} (nonnull : mutex ≠ 0) :
    mutexCall call mutex = .prim call (fun _ => [mutex]) (fun r => r == 0) :=
  ite_eq_right nonnull

/-- The pinned shared-cache leaf stores exactly one four-byte C integer. -/
theorem cache_store_step {s : ThreadState} {m m' : Memory} {value : X86.Word}
    {next : Bool → Thread size Unit} {t : Nat} (headStep : head s.cursor = .action (cacheStore value) next)
    (written : m.writeBytes (s.placement.address sharedCache.start) (le 4 value) = some m') :
    (isa size Unit).step t s m ()
      (.step (s.resume next true) (some [sharedCache.event s.placement .store]) m') :=
  Proofs.Process.Mt.MaurerSqlite.cache_store_step headStep written

/-- The phase relation replays through the PGA process at each live configuration. -/
theorem protocol_replay {C' : Config} (live : C.status = none) (step : ProtocolStep p locks C C') :
    MtReach (isa size Unit) sc Prim.table base C C' :=
  Proofs.Process.Mt.MaurerSqlite.phase_replay live step

theorem protocol_invariant (valid : InitialMemory p m₀)
    (run : MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C) :
    ProtocolInvariant p locks m₀ C :=
  Proofs.Process.Mt.MaurerSqlite.protocol_reachable valid run

theorem phase_unique {a b : Phase} {r s : Registers}
    (h : atPhase p locks a r = atPhase p locks b s) : a = b :=
  Proofs.Process.Mt.MaurerSqlite.phase_unique h

theorem guard_read {m : Memory} (valid : InitialMemory p m) :
    ∃ tag : Byte, p.bytes m lifecycle.start = some tag ∧
      m.readBytes (p.address lifecycle.start) 1 = some [tag] :=
  Proofs.Process.Mt.MaurerSqlite.guard_read valid

theorem checked_tag (tag : Byte) : checked [tag] = if tag = 1 then .body else .leave :=
  Proofs.Process.Mt.MaurerSqlite.checked_tag tag

/-- The link-time config range can be paired with any bounded, disjoint
runtime connection range. -/
theorem pinned_valid (dbBase : Nat)
    (hdb : configBase + size .config ≤ dbBase ∨ dbBase + size .db ≤ configBase)
    (bound : dbBase + size .db ≤ addressLimit) :
    ∃ p : Layout, p.base .config = configBase ∧ p.base .db = dbBase ∧
      p.address sharedCache.start = configBase + 0x14c :=
  Proofs.Process.Mt.MaurerSqlite.pinned_valid dbBase hdb bound

/-- A witness with a synthetic connection range. The config VA is from the
pinned ELF; the actual connection will be placed when its allocation is known. -/
theorem pinned_example : ∃ p : Layout, p.base .config = 0x10f5c0 ∧
    p.base .db = 0x110000 ∧ p.address sharedCache.start = 0x10f70c :=
  pinned_valid 0x110000 (by decide) (by decide)

/-- The guarded connection client meets the single-threaded CSL obligations. -/
theorem safe_thread {t : Nat} {r : TRec ThreadState} {h : ResourceHeap Unit}
    (init : threadInvariant p locks t r h) :
    Safe (procT (isa size Unit) Prim.table base) (resourceInv p locks) post t r h :=
  Proofs.Process.Mt.MaurerSqlite.safe_thread init

/-- Every reachable SC configuration is fault-free, race-free, mutually
exclusive, and satisfies the partial SQLite safety invariant. -/
theorem sc_adequacy (valid : InitialMemory p m₀)
    (run : MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C) :
    ¬ MtFault (isa size Unit) sc Prim.table C ∧
      Good (procT (isa size Unit) Prim.table base) (resourceInv p locks) post
        (enc Prim.table base C) ∧ Safety p locks m₀ C :=
  Proofs.Process.Mt.MaurerSqlite.sc_adequacy valid run

theorem sc_no_race (valid : InitialMemory p m₀)
    (run : MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C) :
    ¬ Race (procT (isa size Unit) Prim.table base) (enc Prim.table base C) :=
  (sc_adequacy valid run).2.1.2.1

/-- The connection protocol preserves each initial config byte, including the
shared-cache integer and mutex callback slots. -/
theorem sc_config_byte (valid : InitialMemory p m₀)
    (run : MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C)
    (a : Addr size) (config : a.1 = .config) : p.bytes C.ms a = p.bytes m₀ a :=
  (sc_adequacy valid run).2.2.2.1.2 _ (by exact fun excluded => excluded ⟨a, config, rfl⟩)

/-- The byte-labelled SC model replays in the process model and observes the
same residual threads and byte memory. -/
theorem sc_projection (initialMem : InitialMemory p m₀) {D : Drf.Cfg (system p n)}
    (run : Drf.ScReach (system p n) n (bufferStart p n m₀) D) :
    ∃ C, MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C ∧
      Represents p locks n C D :=
  Proofs.Process.Mt.MaurerSqlite.sc_projection initialMem run

theorem initial_certificate :
    CertificateInvariant p locks n m₀ (bufferStart p n m₀) (ownership (bufferStart p n m₀)) :=
  Proofs.Process.Mt.MaurerSqlite.initial_certificate

theorem certificate (initialMem : InitialMemory p m₀) :
    Drf.Cert (system p n) n (CertificateInvariant p locks n m₀) :=
  Proofs.Process.Mt.MaurerSqlite.certificate initialMem

/-- Every drained TSO or XL state represents an SC process state satisfying
CSL adequacy and SQLite safety. -/
theorem drained_safety (valid : InitialMemory p m₀) {model : Drf.Model}
    {final : Drf.BCfg (system p n)}
    (run : Drf.BReach model (system p n) n (bufferStart p n m₀).toB final)
    (drained : final.Drained) :
    ∃ C, Represents p locks n C ⟨final.ts, final.mem⟩ ∧
      ¬ MtFault (isa size Unit) sc Prim.table C ∧
      Good (procT (isa size Unit) Prim.table base) (resourceInv p locks) post
        (enc Prim.table base C) ∧ Safety p locks m₀ C :=
  Proofs.Process.Mt.MaurerSqlite.drained_transfer valid (fun _ h => sc_adequacy valid h) run drained

end Silmaril.Process.Mt.MaurerSqlite
