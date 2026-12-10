module

public import Silmaril.X86.ABI.Linux.Defs
import Silmaril.Proofs.X86.ABI.Linux.Catalogue
import Silmaril.Proofs.X86.ABI.Linux.Registers
import Silmaril.Proofs.X86.ABI.Linux.Memory

/-! Laws for Linux selector dispatch, register projection, and memory queries. -/

public section

namespace Silmaril.X86.ABI.Linux

/-! ## Catalogue and selector -/

theorem catalogue_sizes :
    (catalogue .native).length = 383 ∧ (catalogue .i386).length = 459 ∧
    (catalogue .x32).length = 372 :=
  Proofs.catalogue_sizes

theorem lookup_sound {m : Mode} {n : Nat} {s : Signature} (h : lookup m n = some s) :
    s.mode = m ∧ s.number = n ∧ s.prototype.fields.length ≤ 6 ∧
    select s.mode.entry s.eax = some s :=
  Proofs.lookup_sound h

theorem catalogue_select {m : Mode} {s : Signature} (h : s ∈ catalogue m) :
    select s.mode.entry s.eax = some s :=
  Proofs.catalogue_select h

theorem select_mem {e : Entry} {ax : BitVec 32} {s : Signature}
    (h : select e ax = some s) : s ∈ catalogue (e.mode ax) :=
  Proofs.select_mem h

/-! ## Register codecs -/

theorem regBits_le (m : Mode) : m.regBits ≤ 64 :=
  Proofs.regBits_le m

theorem width_le (s : Signature) (i : Slot) : s.width i ≤ s.mode.regBits :=
  Proofs.width_le s i

@[simp] theorem slot_reg (e : Entry) (i : Slot) : e.slot? (e.reg i) = some i :=
  Proofs.slot_reg e i

theorem reg_ne_rax (e : Entry) (i : Slot) : e.reg i ≠ .rax :=
  Proofs.reg_ne_rax e i

@[simp] theorem observe_install (e : Entry) (raw : RawEntry) (st : State) :
    observe e (install e raw st) = raw :=
  Proofs.observe_install e raw st

@[simp] theorem decode_encode {s : Signature} (a : Arguments s) : decode s (encode a) = a :=
  Proofs.decode_encode a

@[simp] theorem decode_encodeReturn {s : Signature} (r : ReturnValue s) :
    decodeReturn s (encodeReturn r) = some r :=
  Proofs.decode_encodeReturn r

theorem select_sound {e : Entry} {ax : BitVec 32} {s : Signature}
    (h : select e ax = some s) : s.mode = e.mode ax ∧ s.eax = ax :=
  Proofs.select_sound h

@[simp] theorem mode_entry (e : Entry) (ax : BitVec 32) : (e.mode ax).entry = e :=
  Proofs.mode_entry e ax

theorem dispatch_encode {s : Signature} (a : Arguments s)
    (h : select s.mode.entry s.eax = some s) :
    dispatch s.mode.entry (encode a) = .known s a :=
  Proofs.dispatch_encode a h

theorem dispatch_packet (e : Entry) (raw : RawEntry) :
    let req := dispatch e raw
    dispatch req.packet.1 req.packet.2 = req :=
  Proofs.dispatch_packet e raw

theorem encode_decodeReturn {s : Signature} (w : Word) (r : ReturnValue s)
    (h : decodeReturn s w = some r) : encodeReturn r = (w.setWidth s.mode.regBits).setWidth 64 :=
  Proofs.encode_decodeReturn w r h

theorem errno_raw (k : Errno) (m : Mode) : errno? (k.raw m) = some k.val :=
  Proofs.errno_raw k m

theorem errno_bounds {n : Nat} (w : BitVec n) {k : Nat} (h : errno? w = some k) :
    1 ≤ k ∧ k ≤ 4095 ∧ w.toInt = -(k : Int) :=
  Proofs.errno_bounds w h

@[simp] theorem canonical_idempotent (s : Signature) (raw : RawEntry) :
    canonical s (canonical s raw) = canonical s raw := by
  simp [canonical]

theorem canonical_eq_iff (s : Signature) (x y : RawEntry) :
    canonical s x = canonical s y ↔ decode s x = decode s y := by
  constructor
  · intro h; simpa [canonical] using congrArg (decode s) h
  · exact congrArg encode

theorem represents_install {m : Mode} {s : Signature} (h : s ∈ catalogue m)
    (a : Arguments s) (st : State) : a.Represents (install s.mode.entry (encode a) st) := by
  simpa [Arguments.Represents] using dispatch_encode a (catalogue_select h)

theorem dispatch_unknown (e : Entry) (raw : RawEntry) (h : select e raw.eax = none) :
    dispatch e raw = .unknown e raw := by
  simp [dispatch, h]

theorem exits_no_result {s : Signature} (h : s.flow = .exits) (r : ReturnValue s) : False := by
  have := r.resumes
  simp [h, Flow.canResume] at this

/-! ## User memory -/

theorem shorten_capacity (vs : List Iovec) (n : Nat) :
    Iovec.capacity (Iovec.shorten vs n) = min (Iovec.capacity vs) n :=
  Proofs.shorten_capacity vs n

theorem shorten_bases (vs : List Iovec) (n : Nat) :
    (Iovec.shorten vs n).map Iovec.base = vs.map Iovec.base :=
  Proofs.shorten_bases vs n

theorem shorten_full (vs : List Iovec) (n : Nat) (h : Iovec.capacity vs ≤ n) :
    Iovec.shorten vs n = vs :=
  Proofs.shorten_full vs n h

theorem first_nul {s : Signature} (q : Query s) (p fuel k n : Nat)
    (h : q.stringSize p fuel k = .ok n) :
    k < n ∧ n ≤ k + fuel ∧ q.scalar q.before (p + (n - 1)) 1 = some 0 ∧
      ∀ j, k ≤ j → j + 1 < n → ∃ v, q.scalar q.before (p + j) 1 = some v ∧ v ≠ 0 :=
  Proofs.first_nul q p fuel k n h

theorem recvfrom_overlap {s : Signature} (q : Query s)
    (hr : Rule.socketOutput 4 5 true ∈ s.rules) (hn : s.name = "recvfrom")
    (addr : q.args.nat 4 ≠ 0)
    (hazard : Iovec.overlaps ⟨q.args.nat 5, 4⟩ ⟨q.args.nat 1, q.args.nat 2⟩ = true) :
    ⟨some 5, some (q.args.nat 5), .metadataOverlap⟩ ∈ q.footprint.issues :=
  Proofs.recvfrom_overlap q hr hn addr hazard

theorem short_batch {s : Signature} (q : Query s) (receive : Bool) (n : Nat)
    (hr : Rule.messages receive ∈ s.rules) (result : q.success? = some n)
    (short : n < q.messageLimit receive) :
    ⟨some 1, some (q.args.nat 1 + n * (8 * s.mode.pointerBytes)), .possibleAttempt n⟩ ∈
      q.footprint.issues :=
  Proofs.short_batch q receive n hr result short

theorem uncovered_pending {s : Signature} (q : Query s) (rules : List Rule) (i : Slot)
    (h : i ∈ s.uncovered rules) :
    Effect.pending ⟨some i, some (q.args.nat i), .external (s.field i).cType⟩ ∈ q.evaluate rules :=
  Proofs.uncovered_pending q rules i h

theorem fetch_permitted {s : Signature} (q : Query s) (mem : Process.Memory)
    (access : Process.Access) (p n : Nat) (data : Payload n)
    (h : q.fetch (.ofMemory mem access) p n = some data) :
    mem.Permitted access p n ∧ mem.readWith access p n = some data.val :=
  Proofs.fetch_permitted q mem access p n data h

theorem fetch_written {s : Signature} (q : Query s) (pre post : Process.Memory)
    (p n : Nat) (data : Payload n) (h : q.fetch (.written pre post) p n = some data) :
    pre.Permitted .write p n ∧ Process.Memory.readBacking post.bytes p n = some data.val :=
  Proofs.fetch_written q pre post p n data h

theorem reply_projection (req : Call Arguments) (rax : Word) (pre post : Snapshot)
    (limits : Limits) :
    ((enrich req pre limits).replyWith? rax pre post limits).map
      ((withMemory pre limits).response req) = req.reply? rax :=
  Proofs.reply_projection req rax pre post limits

@[simp] theorem erase_enrich (req : Call Arguments) (before : Snapshot) (limits : Limits) :
    erase (enrich req before limits) = req := by
  cases req <;> rfl

theorem transferred_le {s : Signature} (q : Query s) (n : Nat) : q.transferred n ≤ n :=
  Nat.min_le_left _ _

end Silmaril.X86.ABI.Linux
