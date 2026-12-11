module

public import ShortVeir.Defs

namespace ShortVeir
open Veir Silmaril.Machine.Ghidra.Varint
open Codec (State Event)
open CodecOracle (layout)
open Short (Call)

variable {ctx : WfIRContext OpCode} {fn : OperationPtr} {c : Call} {s t : State}

private theorem Suffix.trans (h : Suffix xs ys) (k : Suffix ys zs) : Suffix xs zs :=
  ⟨h.1.trans k.1, fun i hi => (h.2 i hi).trans (k.2 i hi)⟩

private theorem reports_unique (h : Reports s tape m ys n t) (k : Reports s tape m ys n' t') :
    n = n' ∧ t = t' := by
  obtain ⟨output,base,tail,bytes,events⟩ := h
  obtain ⟨output',base',tail',bytes',events'⟩ := k
  have val := output.2.2.1.symm.trans output'.2.2.1
  have eq := congrArg unsigned (Option.some.inj val)
  have count : n = n' := by
    apply UInt64.toNat_inj.mp
    simpa [unsigned, word] using eq
  have same := bytes.unique bytes'
    (Suffix.trans ⟨tail.1.symm, fun i hi => (tail.2 i hi).symm⟩ tail')
  cases t; cases t'
  grind

public theorem Executes.unique {cert : Accepted ctx fn}
    (h : Executes cert c s m ticks n t u) (k : Executes cert c s m ticks' n' t' u') :
    ticks = ticks' ∧ n = n' ∧ t = t' ∧ u = u' := by
  obtain ⟨a,tape,ys,ha,w,_,r⟩ := h
  obtain ⟨a',tape',ys',ha',w',_,r'⟩ := k
  cases Option.some.inj (ha.symm.trans ha')
  obtain ⟨rfl,rfl,rfl,rfl⟩ := w.unique w'
  obtain ⟨rfl,rfl⟩ := reports_unique r r'
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem finish (cert : Accepted ctx fn) (arg : arguments c = some (inputs pc x))
    (plan : Plan (initial pc x) m ticks tape u n.toNat)
    (base : t.base = s.base) (tail : Suffix s.bytes t.bytes)
    (rep : Represents t.bytes u) (es : appendTape s.events tape = some t.events) :
    Executes cert c s m ticks n t u := by
  obtain ⟨ys,w,ret⟩ := plan.walk cert (s := ⟨.empty ctx,m⟩)
    (by intro i v h; cases h) rfl
  exact ⟨_,_,ys,arg,w,w.function cert,ret,base,tail,rep,es⟩

private def rd (s : State) (p v : Nat) : State :=
  { s with events := s.events.push ⟨.load, .buffer, p, 1, v⟩ }

private def wr (s : State) (p n v : Nat) : State :=
  { s with bytes := write s.bytes p n v,
           events := s.events.push ⟨.store, if p = 32 then .result else .buffer, p, n, v⟩ }

private theorem store (base : s.base = 0) (size : 80 ≤ s.bytes.size)
    (place : (p = 16 ∨ p = 17) ∧ n = 1 ∨ p = 32 ∧ n = 8) (bound : v < 256^n) :
    Codec.store layout s p n v = .ok (wr s p n v) := by
  rcases place with ⟨rfl | rfl, rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Codec.store, Codec.region, layout, wr, write, base,
      show 17 ≤ s.bytes.size by omega, show 18 ≤ s.bytes.size by omega,
      show 40 ≤ s.bytes.size by omega, Nat.mod_eq_of_lt bound] <;> rfl

private theorem load (base : s.base = 0) (size : 80 ≤ s.bytes.size)
    (place : p = 16 ∨ p = 17) (val : s.bytes[p]? = some (some a)) :
    Codec.load layout s p = .ok (a.toNat, rd s p a.toNat) := by
  rcases place with rfl | rfl <;>
    simp [Codec.load, Codec.region, layout, rd, base, val,
      show 17 ≤ s.bytes.size by omega, show 18 ≤ s.bytes.size by omega] <;> rfl

private theorem fields (k tag p n v : Nat) (hv : v < 2^64) :
    (event k tag p n v).toList.mapM unsigned =
      some [k % 2^64, tag % 2^64, p % 2^64, n % 2^64, v] := by
  simp [event, unsigned, word, Nat.mod_eq_of_lt hv]

private theorem putOne (cert : Accepted ctx fn) (x : UInt64) (hx : x.toNat < 128)
    (base : s.base = 0) (rep : Represents s.bytes m) :
    ∃ t u, Short.putSpec x s layout = .ok (1,t) ∧ Executes cert (.put x) s m 10 1 t u := by
  let t := wr s 16 1 x.toNat
  have store1 := store base rep.1 (p := 16) (n := 1) (v := x.toNat) (by decide) (by omega)
  obtain ⟨rep',tail⟩ := rep.save (p := 16) (n := 1) (v := x.toNat) (by decide) (by decide)
  refine ⟨t, _, ?_, finish cert rfl (planPut1 _ hx m rep.2.1) rfl tail rep' ?_⟩
  · simp [Short.putSpec, CodecOracle.abi.1, hx, show layout.buffer = 16 from rfl, store1, t]
    rfl
  · simp [appendTape, decodeEvent, t, wr, fields _ _ _ _ _ x.toNat_lt]

private theorem putTwo (cert : Accepted ctx fn) (x : UInt64) (hl : 128 ≤ x.toNat)
    (hx : x.toNat < 16384) (base : s.base = 0) (rep : Represents s.bytes m) :
    ∃ t u, Short.putSpec x s layout = .ok (2,t) ∧ Executes cert (.put x) s m 19 2 t u := by
  let a := x.toNat % 128
  let b := 128 + x.toNat / 128
  let q := wr s 17 1 a
  let t := wr q 16 1 b
  have ha : a < 256 := by unfold a; omega
  have hb : b < 256 := by unfold b; omega
  have first := store base rep.1 (p := 17) (n := 1) (v := a) (by decide) ha
  obtain ⟨rep',tail⟩ := rep.save (p := 17) (n := 1) (v := a) (by decide) (by decide)
  have second := store (s := q) base rep'.1 (p := 16) (n := 1) (v := b) (by decide) hb
  obtain ⟨rep'',tail'⟩ := rep'.save (p := 16) (n := 1) (v := b) (by decide) (by decide)
  refine ⟨t, _, ?_, finish cert rfl (planPut2 _ hl hx m rep.2.1) rfl (tail.trans tail') rep'' ?_⟩
  · simp only [Short.putSpec, CodecOracle.abi.1, show ¬x.toNat < 128 by omega, ↓reduceIte]
    change (Codec.store layout s 17 1 a >>= fun z =>
      Codec.store layout z 16 1 b >>= fun y => .ok (2,y)) = _
    rw [first]
    change (Codec.store layout q 16 1 b >>= _) = _
    rw [second]
    rfl
  · change appendTape s.events [event 1 0 17 1 a, event 1 0 16 1 b] = _
    simp [appendTape, decodeEvent, t, q, wr, fields _ _ _ _ a (by omega),
      fields _ _ _ _ b (by omega)]

private theorem getOne (cert : Accepted ctx fn) (a : UInt8) (ha : a.toNat < 128)
    (first : s.bytes[16]? = some (some a)) (base : s.base = 0) (rep : Represents s.bytes m) :
    ∃ t u, Short.getSpec s layout = .ok (1,t) ∧ Executes cert .get s m 15 1 t u := by
  let q := rd s 16 a.toNat
  let t := wr q 32 8 a.toNat
  have rd1 := load base rep.1 (by decide) first
  have st := store (s := q) base rep.1 (p := 32) (n := 8) (v := a.toNat) (by decide) (by omega)
  obtain ⟨rep',tail⟩ := rep.save (p := 32) (n := 8) (v := a.toNat) (by decide) (by decide)
  have plan := planGet1 a ha m rep.2.1 (rep.read (by decide) first)
  have wt : t.bytes = write s.bytes 32 8 a.toNat := by simp only [t, wr, rd, q]
  rw [← wt] at tail rep'
  refine ⟨t, save m 32 8 a.toNat, ?_,
    finish (pc := 272) (x := 0) cert rfl plan (by simp only [t, q, wr, rd]) tail rep' ?_⟩
  · simp only [Short.getSpec, CodecOracle.abi.1, show layout.buffer = 16 from rfl,
      show layout.result = 32 from rfl, rd1]
    change (if a.toNat < 128 then Codec.store layout q 32 8 a.toNat >>= _ else _) = _
    rw [ite_eq_left ha, st]
    rfl
  · simp [appendTape, decodeEvent, t, q, wr, rd, fields _ _ _ _ a.toNat (by omega)]

private theorem getTwo (cert : Accepted ctx fn) (a b : UInt8)
    (ha : 128 ≤ a.toNat) (hb : b.toNat < 128) (first : s.bytes[16]? = some (some a))
    (second : s.bytes[17]? = some (some b)) (base : s.base = 0) (rep : Represents s.bytes m) :
    ∃ t u, Short.getSpec s layout = .ok (2,t) ∧ Executes cert .get s m 26 2 t u := by
  let v := (a.toNat - 128) * 128 + b.toNat
  have := a.toNat_lt
  have hv : v < 2^64 := by unfold v; omega
  let q := rd s 16 a.toNat
  let r := rd q 17 b.toNat
  let t := wr r 32 8 v
  have rd1 := load base rep.1 (by decide) first
  have rd2 := load (s := q) (p := 17) (a := b) base rep.1 (by decide) second
  have st := store (s := r) base rep.1 (p := 32) (n := 8) (v := v) (by decide) hv
  obtain ⟨rep',tail⟩ := rep.save (p := 32) (n := 8) (v := v) (by decide) (by decide)
  have plan := planGet2 a b ha hb m rep.2.1 (rep.read (by decide) first) (rep.read (by decide) second)
  have wt : t.bytes = write s.bytes 32 8 v := by simp only [t, wr, rd, q, r]
  rw [← wt] at tail rep'
  refine ⟨t, save m 32 8 v, ?_,
    finish (pc := 272) (x := 0) cert rfl plan (by simp only [t, r, q, wr, rd]) tail rep' ?_⟩
  · simp only [Short.getSpec, CodecOracle.abi.1, show layout.buffer = 16 from rfl, rd1]
    change (if a.toNat < 128 then _ else Codec.load layout q 17 >>= _) = _
    rw [ite_eq_right (by omega), rd2]
    change (Codec.store layout r 32 8 v >>= _) = _
    rw [st]
    rfl
  · change appendTape s.events [event 0 0 16 1 a.toNat, event 0 0 17 1 b.toNat, event 1 1 32 8 v] = _
    simp [appendTape, decodeEvent, t, q, r, wr, rd, fields _ _ _ _ a.toNat (by omega),
      fields _ _ _ _ b.toNat (by omega), fields _ _ _ _ v hv]

public theorem completes (cert : Accepted ctx fn) (input : CodecOracle.Input c s)
    (base : s.base = 0) (rep : Represents s.bytes m) :
    ∃ ticks n t u, ticks ≤ 26 ∧ Short.callSpec c s layout = .ok (n,t) ∧
      Executes cert c s m ticks n t u := by
  cases input with
  | @put x _ hx =>
    by_cases h : x.toNat < 128
    · obtain ⟨t,u,spec,exec⟩ := putOne cert x h base rep
      exact ⟨10,1,t,u,by decide,spec,exec⟩
    · obtain ⟨t,u,spec,exec⟩ := putTwo cert x (by omega) hx base rep
      exact ⟨19,2,t,u,by decide,spec,exec⟩
  | one a first ha =>
    obtain ⟨t,u,spec,exec⟩ := getOne cert a ha first base rep
    exact ⟨15,1,t,u,by decide,spec,exec⟩
  | two a b first ha second hb =>
    obtain ⟨t,u,spec,exec⟩ := getTwo cert a b ha hb first second base rep
    exact ⟨26,2,t,u,by decide,spec,exec⟩

end ShortVeir
