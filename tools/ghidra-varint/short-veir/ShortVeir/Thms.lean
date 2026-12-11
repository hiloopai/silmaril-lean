module

public import ShortVeir.Defs
public import ShortVeir.Binding
public import ShortVeir.History
import ShortVeir.Programs
import ShortVeir.Replies

/-! The VeIR execution theorems require only structural acceptance and
input conditions. Oracle results refer to CodecOracle's checked snapshot. -/

public section

namespace ShortVeir
open Veir Silmaril.Machine.Ghidra.Varint Monotonicity
open CodecOracle (layout Backing Input Scoped oracle ready ShortProgram)
open Codec (State)
open Short (Call)
variable {ctx : WfIRContext OpCode} {fn : OperationPtr} (cert : Accepted ctx fn)
variable {m : MemoryState} {s : State} {c : Call} {p q : Program Call}

theorem put_one (x : UInt64) (small : x.toNat < 128) (obj : m.objects = objects) :
    Returns cert (inputs 192 x.toNat) m 10 [event 1 0 16 1 x.toNat]
      (save m 16 1 x.toNat) 1 :=
  Proofs.returns cert (planPut1 _ small m obj)

theorem put_two (x : UInt64) (large : 128 ≤ x.toNat) (short : x.toNat < 16384)
    (obj : m.objects = objects) :
    let lo := x.toNat % 128
    let hi := 128 + x.toNat / 128
    Returns cert (inputs 192 x.toNat) m 19 [event 1 0 17 1 lo, event 1 0 16 1 hi]
      (save (save m 17 1 lo) 16 1 hi) 2 :=
  Proofs.returns cert (planPut2 _ large short m obj)

theorem get_one (a : UInt8) (low : a.toNat < 128) (obj : m.objects = objects)
    (first : present m 16 a) :
    Returns cert (inputs 272 0) m 15 [event 0 0 16 1 a.toNat, event 1 1 32 8 a.toNat]
      (save m 32 8 a.toNat) 1 :=
  Proofs.returns cert (planGet1 a low m obj first)

/-- Includes a zero high digit and returns two even for an overlong wire input. -/
theorem get_two (a b : UInt8) (high : 128 ≤ a.toNat) (low : b.toNat < 128)
    (obj : m.objects = objects) (first : present m 16 a) (second : present m 17 b) :
    let v := (a.toNat - 128) * 128 + b.toNat
    Returns cert (inputs 272 0) m 26
      [event 0 0 16 1 a.toNat, event 0 0 17 1 b.toNat, event 1 1 32 8 v]
      (save m 32 8 v) 2 :=
  Proofs.returns cert (planGet2 a b high low m obj first second)

theorem execution (hs : Backing s) (hc : Input c s) (rep : Represents s.bytes m) :
    ∃ ticks n t u, ticks ≤ 26 ∧ Executes cert c s m ticks n t u ∧
      CodecOracle.invoke c s = some (n,t) ∧ Backing t ∧ Input .get t ∧ Represents t.bytes u :=
  Proofs.execution cert hs hc rep

open GhidraReplay.Codec in
/-- Both budgets can grow. The same history, terminal SSA state, native
memory and returned vector work at every sufficient budget. -/
theorem replay (hs : Backing s) (hc : Input c s) (rep : Represents s.bytes m)
    (marker : BlockPtr → Bool) :
    ∃ args n t ys, ∃ hist : History, ∃ u : InterpreterState ctx,
      ∃ hb : emitted.entry.InBounds ctx.raw, arguments c = some args ∧
        CodecOracle.invoke c s = some (n,t) ∧ invoke cert args m = .ok (u.memory, ys) ∧
        Reports s (tapeOf hist) u.memory ys n t ∧ hist.size ≤ 26 ∧
        ∀ ticks fuel, 26 ≤ ticks → 26 ≤ fuel →
          run marker ticks fuel emitted.entry args ⟨.empty ctx,m⟩ hb = .ok (hist, some (u,ys)) := by
  obtain ⟨steps,n,t,_,bound,⟨args,tape,ys,entry,w,fnEq,obs⟩,src,_⟩ := execution cert hs hc rep
  obtain ⟨hb,hist,u,len,events,eq,done⟩ := w.bounded marker #[]
  change tapeOf hist = tape at events
  change hist.size = 0 + steps at len
  exact ⟨args,n,t,ys,hist,u,hb,entry,src,eq.symm ▸ fnEq,
    by rwa [events, eq],by omega,fun a b ha hb => done a b (by omega) (by omega)⟩

theorem call_iff (hs : Backing s) (hc : Input c s) (y : Reply) :
    target cert c s layout y ↔ oracle c s layout y :=
  (Proofs.spec_iff cert hs hc y).trans (Proofs.oracle_spec hs hc y).symm

theorem runs_iff (h : Scoped p s) (y : Outcome) :
    runs (target cert) p s layout y ↔ runs oracle p s layout y :=
  Proofs.runs_iff cert h y

/-- Start from any representing memory. Each continuation receives the
previous invocation's actual VeIR memory, including both native objects. -/
theorem threaded_iff (h : Scoped p s) (rep : Represents s.bytes m) (y : Outcome) :
    runs oracle p s layout y ↔
      ∃ ns t u, y = .ok (ns,t) ∧ Threads cert p s m ns t u ∧ Represents t.bytes u :=
  Proofs.threaded cert h rep y

theorem completed (h : Scoped p s) : ∃ ns t, runs (target cert) p s layout (.ok (ns,t)) := by
  obtain ⟨ns,t,ran⟩ := CodecOracle.completed h
  exact ⟨ns,t,(runs_iff cert h _).mpr ran⟩

theorem order {d : Domain} (scope : ∀ s l, d s l → l = layout ∧ Scoped p s ∧ Scoped q s) :
    RefinesOn d (runs oracle p) (runs oracle q) ↔
      RefinesOn d (runs (target cert) p) (runs (target cert) q) :=
  Proofs.order cert scope

theorem short_order (hp : ShortProgram p) (hq : ShortProgram q) :
    RefinesOn ready (runs oracle p) (runs oracle q) ↔
      RefinesOn ready (runs (target cert) p) (runs (target cert) q) :=
  order cert (fun _ _ h => ⟨h.1, CodecOracle.ready_scoped hp ⟨rfl,h.2⟩,
    CodecOracle.ready_scoped hq ⟨rfl,h.2⟩⟩)

theorem inclusions (hp : ShortProgram p) :
    RefinesOn ready (runs (target cert) p) (runs oracle p) ∧
      RefinesOn ready (runs oracle p) (runs (target cert) p) := by
  constructor <;> intro s l h y hy <;> cases h.1
  · exact (runs_iff cert (CodecOracle.ready_scoped hp h) y).mp hy
  · exact (runs_iff cert (CodecOracle.ready_scoped hp h) y).mpr hy

/-- Adding a second pair widens behavior even though both counts agree. -/
theorem strict_pair :
    let p := CodecOracle.pair 128
    let q := Monotonicity.Program.choice p (CodecOracle.pair 129)
    RefinesOn ready (runs (target cert) p) (runs (target cert) q) ∧
      ¬ RefinesOn ready (runs (target cert) q) (runs (target cert) p) := by
  have a : ShortProgram (CodecOracle.pair 128) := ⟨by change _ < 16384; decide, trivial⟩
  have b : ShortProgram (.choice (CodecOracle.pair 128) (CodecOracle.pair 129)) :=
    ⟨a, by change _ < 16384; decide, trivial⟩
  exact ⟨(short_order cert a b).mp CodecOracle.strict_pair.1,
    fun h => CodecOracle.strict_pair.2 ((short_order cert b a).mpr h)⟩

theorem pcode_order (hp : ShortProgram p) (hq : ShortProgram q) :
    RefinesOn ready (translated p) (translated q) ↔
      RefinesOn ready (runs (target cert) p) (runs (target cert) q) :=
  (CodecOracle.short_order hp hq).symm.trans (short_order cert hp hq)

theorem sequence_mono {d post : Domain} {p' q' : Program Call}
    (headRef : RefinesOn d (runs (target cert) p) (runs (target cert) p'))
    (suffix : RefinesOn post (runs (target cert) q) (runs (target cert) q'))
    (reach : ∀ s l, d s l → ∀ ns t, runs (target cert) p s l (.ok (ns,t)) → post t l) :
    RefinesOn d (runs (target cert) (.seq p q)) (runs (target cert) (.seq p' q')) :=
  Monotonicity.sequence_mono headRef suffix reach

/-- No extra reachability premise on the invariant ready domain. -/
theorem short_sequence_mono {p' q' : Program Call}
    (hp : ShortProgram p) (hp' : ShortProgram p') (hq : ShortProgram q) (hq' : ShortProgram q')
    (first : RefinesOn ready (runs oracle p) (runs oracle p'))
    (last : RefinesOn ready (runs oracle q) (runs oracle q')) :
    RefinesOn ready (runs (target cert) (.seq p q)) (runs (target cert) (.seq p' q')) :=
  sequence_mono cert ((short_order cert hp hp').mp first) ((short_order cert hq hq').mp last)
    (Proofs.reach cert hp)

theorem roundtrip (x : UInt64) (hx : x.toNat < 16384) (hs : Backing s) (rep : Represents s.bytes m) :
    ∃ t u, Threads cert (CodecOracle.pair x) s m [measured x, measured x] t u ∧
      t.events.back? = some ⟨.store, .result, 32, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → present u (32+i) (x.toNat / 256^i).toUInt8 :=
  Proofs.roundtrip cert x hx hs rep

end ShortVeir
