module

public import Silmaril.Process.Mt.X86.Acc.Defs
public import Silmaril.Process.Mt.Refine.Defs
import Silmaril.X86.MemEvent.Thms

/-!
# Proofs: the x86 access-list extractor meets `ScOk`

The header is `Silmaril/Process/Mt/X86/Acc/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.X86.Acc

open Silmaril.X86 (Word State Byte)
open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.X86
open Silmaril.X86.MemEvent (Event Patched writeSet readSet rmEv rm8Ev memEv strAccesses
  stosdAccesses str9FsNewAccesses narrowAccesses)

/-! ## Replaying a write set -/

/-- The step `m ↦ m'` kept the mapping list, changed bytes only in `W`, and left every byte
of `W` backed. -/
structure Replays (W : Nat → Prop) (m m' : Memory) : Prop where
  regions : m'.regions = m.regions
  outside : ∀ a, ¬ W a → m'.bytes[a]? = m.bytes[a]?
  backed : ∀ a, W a → (m'.bytes[a]?).isSome = true

theorem Replays.of_patched {W : Nat → Prop} {m m' : Memory} (h : Patched W m m' m m') :
    Replays W m m' :=
  ⟨h.regions, h.outside, fun a ha => (h.wrote a ha).2⟩

theorem Replays.congr {W W' : Nat → Prop} {m m' : Memory} (h : Replays W m m')
    (hw : ∀ a, W' a ↔ W a) : Replays W' m m' :=
  ⟨h.regions, fun a ha => h.outside a (fun hw' => ha ((hw a).2 hw')),
    fun a ha => h.backed a ((hw a).1 ha)⟩

theorem Replays.none {W : Nat → Prop} (m : Memory) (hw : ∀ a, ¬ W a) : Replays W m m :=
  ⟨rfl, fun _ _ => rfl, fun a ha => absurd ha (hw a)⟩

theorem memory_ext {a b : Memory} (hr : a.regions = b.regions) (hb : a.bytes = b.bytes) :
    a = b := by
  cases a; cases b; cases hr; cases hb; rfl

/-- Some entry of `L` covers byte `a`. -/
def CovL (L : List BufEntry) (a : Nat) : Prop := ∃ e ∈ L, e.1 ≤ a ∧ a < e.1 + e.2.length

theorem overlay_regions (n : Memory) (L : List BufEntry) : (overlay n L).regions = n.regions := by
  induction L generalizing n with
  | nil => rfl
  | cons e L ih => exact ih _

/-- Overlaying entries whose bytes are those of `m'`: covered bytes are `m'`'s, the others
`n`'s. -/
theorem overlay_get (m' : Memory) (L : List BufEntry)
    (hL : ∀ e ∈ L, ∀ i (hi : i < e.2.length), m'.bytes[e.1 + i]? = some e.2[i]) (n : Memory)
    (a : Nat) :
    (CovL L a → (overlay n L).bytes[a]? = m'.bytes[a]?) ∧
      (¬ CovL L a → (overlay n L).bytes[a]? = n.bytes[a]?) := by
  induction L generalizing n with
  | nil => exact ⟨fun ⟨_, h, _⟩ => absurd h (List.not_mem_nil), fun _ => rfl⟩
  | cons e L ih =>
    have ih' := ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
      { n with bytes := Memory.install n.bytes e.1 e.2 }
    have hov : overlay n (e :: L) = overlay { n with bytes := Memory.install n.bytes e.1 e.2 } L :=
      rfl
    rw [hov]
    by_cases hc : CovL L a
    · exact ⟨fun _ => ih'.1 hc, fun h => absurd (let ⟨e', he', hh⟩ := hc;
        ⟨e', List.mem_cons_of_mem _ he', hh⟩) h⟩
    · rw [ih'.2 hc]
      by_cases he : e.1 ≤ a ∧ a < e.1 + e.2.length
      · refine ⟨fun _ => ?_, fun h => absurd ⟨e, List.mem_cons_self, he⟩ h⟩
        have hi : a - e.1 < e.2.length := by omega
        have h1 := Memory.install_get n.bytes e.1 e.2 (a - e.1) hi
        have h2 := hL e List.mem_cons_self (a - e.1) hi
        have ha : e.1 + (a - e.1) = a := by omega
        rw [ha] at h1 h2
        simp only [Std.ExtHashMap.get?_eq_getElem?] at h1
        show (Memory.install n.bytes e.1 e.2)[a]? = _
        rw [h1, h2]
      · refine ⟨fun ⟨e', he', hh⟩ => ?_, fun _ => ?_⟩
        · rcases List.mem_cons.1 he' with rfl | he'
          · exact absurd hh he
          · exact absurd ⟨e', he', hh⟩ hc
        · have := Memory.install_outside n.bytes e.1 e.2 a (by omega)
          simpa only [Std.ExtHashMap.get?_eq_getElem?] using this

theorem writesOf_cov (es : List Event) (m' : Memory) (a : Nat) :
    CovL (writesOf es m') a ↔ writeSet es a := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨e, he, hpe⟩ := List.mem_filterMap.1 hp
    by_cases hw : e.kind.writes = true
    · simp only [hw, ite_true, Option.some.injEq] at hpe
      subst hpe
      exact ⟨e, he, hw, h1, by simpa using h2⟩
    · simp [hw] at hpe
  · rintro ⟨e, he, hw, h1, h2⟩
    exact ⟨(e.addr, (List.range e.size).map fun i => m'.bytes.getD (e.addr + i) 0),
      List.mem_filterMap.2 ⟨e, he, by simp [hw]⟩, h1, by simpa using h2⟩

/-- **Replay**: if a step `m ↦ m'` changed only the write set of `es`, kept the mapping list and
left the write set backed, then replaying the write set of `es`, with the bytes of `m'`, onto
`m` gives `m'` (`Memory.bytes` is an extensional hash map). -/
theorem replay_eq {es : List Event} {m m' : Memory} (h : Replays (writeSet es) m m') :
    overlay m (writesOf es m') = m' := by
  have hL : ∀ e ∈ writesOf es m', ∀ i (hi : i < e.2.length), m'.bytes[e.1 + i]? = some e.2[i] := by
    intro p hp i hi
    obtain ⟨e, he, hpe⟩ := List.mem_filterMap.1 hp
    by_cases hw : e.kind.writes = true
    · simp only [hw, ite_true, Option.some.injEq] at hpe
      subst hpe
      simp only [List.length_map, List.length_range] at hi
      have hb := h.backed (e.addr + i) ⟨e, he, hw, by omega, by omega⟩
      simp only [List.getElem_map, List.getElem_range, Std.ExtHashMap.getD_eq_getD_getElem?]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hb
      rw [hv]; rfl
    · simp [hw] at hpe
  refine memory_ext ((overlay_regions m _).trans h.regions.symm) (Std.ExtHashMap.ext_getElem? ?_)
  intro a
  have hg := overlay_get m' _ hL m a
  by_cases hc : CovL (writesOf es m') a
  · exact hg.1 hc
  · rw [hg.2 hc]
    exact (h.outside a ((writesOf_cov es m' a).not.1 hc)).symm

/-! ## Single stores and operand writes -/

open Silmaril.X86.Ext (storeN)

theorem storeN_replays {m m' : Memory} {addr : Word} {k : Nat} {v : Word}
    (h : storeN m addr k v = some m') :
    Replays (fun b => addr.toNat ≤ b ∧ b < addr.toNat + k) m m' := by
  unfold storeN Memory.writeBytes at h
  split at h
  · cases h
    refine ⟨rfl, fun b hb => ?_, fun b hb => ?_⟩
    · have := Memory.install_outside m.bytes addr.toNat (Silmaril.X86.Ext.leBytes v k) b
        (by simp only [Silmaril.X86.Ext.length_leBytes]; omega)
      simpa only [Std.ExtHashMap.get?_eq_getElem?] using this
    · have := Memory.install_get m.bytes addr.toNat (Silmaril.X86.Ext.leBytes v k)
        (b - addr.toNat) (by simp only [Silmaril.X86.Ext.length_leBytes]; omega)
      have e : addr.toNat + (b - addr.toNat) = b := by omega
      rw [e] at this
      simp only [Std.ExtHashMap.get?_eq_getElem?] at this
      show (Memory.install m.bytes addr.toNat _)[b]?.isSome = true
      rw [this]; rfl
  · cases h

theorem writeSet_one (k : Silmaril.X86.MemEvent.Kind) (A n : Nat) (lk : Bool) (b : Nat) :
    writeSet [⟨k, A, n, lk⟩] b ↔ k.writes = true ∧ A ≤ b ∧ b < A + n := by
  simp [writeSet, Silmaril.X86.MemEvent.Event.Covers]

theorem writeSet_nil (b : Nat) : ¬ writeSet [] b := by simp [writeSet]

theorem writeSet_load_store (A B n : Nat) (b : Nat) :
    writeSet [⟨.load, A, n, false⟩, ⟨.store, B, n, false⟩] b ↔ B ≤ b ∧ b < B + n := by
  simp [writeSet, Silmaril.X86.MemEvent.Event.Covers, Silmaril.X86.MemEvent.Kind.writes]

/-- A store of `k` bytes, replayed as one `store`/`rmw` event. -/
theorem storeN_replays_ev {m m' : Memory} {addr : Word} {k : Nat} {v : Word}
    {kd : Silmaril.X86.MemEvent.Kind} (hk : kd.writes = true) (h : storeN m addr k v = some m') :
    Replays (writeSet [⟨kd, addr.toNat, k, false⟩]) m m' :=
  (storeN_replays h).congr fun b => by rw [writeSet_one]; simp [hk]

theorem writeSet_rmEv_load (n : Nat) (op : Silmaril.X86.Ext.RM) (s : State) (next : Word)
    (b : Nat) : ¬ writeSet (rmEv .load false n op s next) b := by
  cases op <;> simp [rmEv, memEv, writeSet, Silmaril.X86.MemEvent.Kind.writes]

theorem writeSet_rm8Ev_load (op : Silmaril.X86.Ext8.RM8) (s : State) (next : Word)
    (b : Nat) : ¬ writeSet (rm8Ev .load false op s next) b := by
  cases op <;> simp [rm8Ev, memEv, writeSet, Silmaril.X86.MemEvent.Kind.writes]

theorem writeNarrow_replays {dst : Silmaril.X86.Ext.RM} {v : BitVec 16} {s c : State}
    {m m' : Memory} {next : Word}
    (h : Silmaril.X86.Ext.writeNarrow .w dst v s m next = some (c, m')) :
    Replays (writeSet (rmEv .rmw false 2 dst s next)) m m' := by
  cases dst with
  | reg r =>
    simp only [Silmaril.X86.Ext.writeNarrow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Replays.none m (by simp [rmEv, writeSet])
  | mem a =>
    simp only [Silmaril.X86.Ext.writeNarrow, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨m1, h1, -, rfl⟩ := h
    exact storeN_replays_ev rfl h1

theorem rm8Write_replays {dst : Silmaril.X86.Ext8.RM8} {v : BitVec 8} {s c : State}
    {m m' : Memory} {next : Word} (h : dst.write v s m next = some (c, m')) :
    Replays (writeSet (rm8Ev .rmw false dst s next)) m m' := by
  cases dst with
  | reg r =>
    simp only [Silmaril.X86.Ext8.RM8.write, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Replays.none m (by simp [rm8Ev, writeSet])
  | mem a =>
    simp only [Silmaril.X86.Ext8.RM8.write, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨m1, h1, -, rfl⟩ := h
    exact storeN_replays_ev rfl h1

/-! ## The families defined here -/

theorem retire_ok {next : Word} {r : Option (State × Memory)} {c : State} {m' : Memory}
    (h : Silmaril.X86.Ext.retire next r = .ok c m') : ∃ c0, r = some (c0, m') := by
  cases r with
  | none => cases h
  | some p => obtain ⟨c0, m0⟩ := p; simp only [Silmaril.X86.Ext.retire] at h; cases h; exact ⟨_, rfl⟩

/-- The string forms change exactly their store. -/
theorem execStr_replays {i : Silmaril.X86.Str9.Str} {s c : State} {m m' : Memory} {next : Word}
    (h : Silmaril.X86.Str9.execStr i s m next = .ok c m') :
    Replays (writeSet (strAccesses i s)) m m' := by
  cases i with
  | movsb =>
    simp only [Silmaril.X86.Str9.execStr] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i m1 hst
        cases h
        exact (storeN_replays hst).congr fun b => by
          simp only [strAccesses]; rw [writeSet_load_store]
  | repMovsq =>
    simp only [Silmaril.X86.Str9.execStr] at h
    by_cases h0 : s.read .rcx = 0
    · simp only [h0, ite_true] at h; cases h
      exact Replays.none m (by simp [strAccesses, h0, writeSet])
    · simp only [h0, ite_false] at h
      split at h
      · cases h
      · simp only [Silmaril.X86.Str9.repElem] at h
        split at h
        · cases h
        · rename_i m1 hst
          cases h
          exact (storeN_replays hst).congr fun b => by
            simp only [strAccesses, h0, ite_false]; rw [writeSet_load_store]
  | repStosq =>
    simp only [Silmaril.X86.Str9.execStr] at h
    by_cases h0 : s.read .rcx = 0
    · simp only [h0, ite_true] at h; cases h
      exact Replays.none m (by simp [strAccesses, h0, writeSet])
    · simp only [h0, ite_false, Silmaril.X86.Str9.repElem] at h
      split at h
      · cases h
      · rename_i m1 hst
        cases h
        simpa only [strAccesses, h0, ite_false] using storeN_replays_ev rfl hst

/-- One element of `rep stosd` changes exactly its store. -/
theorem execStosd_replays {s c : State} {m m' : Memory} {next : Word}
    (h : Silmaril.X86.Str9FsX.execStosd s m next = .ok c m') :
    Replays (writeSet (stosdAccesses s)) m m' := by
  simp only [Silmaril.X86.Str9FsX.execStosd] at h
  by_cases h0 : s.read .rcx = 0
  · simp only [h0, ite_true] at h; cases h
    exact Replays.none m (by simp [stosdAccesses, h0, writeSet])
  · simp only [h0, ite_false] at h
    split at h
    · cases h
    · rename_i m1 hst
      cases h
      simpa only [stosdAccesses, h0, ite_false] using storeN_replays_ev rfl hst

section Narrow
open Silmaril.X86.Narrow9

theorem shift16_replays {op : Silmaril.X86.Ext.ShiftOp} {dst : Silmaril.X86.Ext.RM}
    {count : Silmaril.X86.Ext.Count} {s c : State} {m m' : Memory} {next : Word}
    (h : shift16Step op dst count s m next = .ok c m') :
    Replays (writeSet (if maskedCount count s = 0 then rmEv .load false 2 dst s next
      else rmEv .rmw false 2 dst s next)) m m' := by
  unfold shift16Step at h
  split at h
  · cases h
  · by_cases h0 : maskedCount count s = 0
    · simp only [h0, ite_true, Silmaril.X86.Ext.retire] at h ⊢
      cases h
      exact Replays.none m (writeSet_rmEv_load 2 dst s next)
    · simp only [h0, ite_false] at h ⊢
      obtain ⟨c0, hc0⟩ := retire_ok h
      obtain ⟨⟨c1, m1⟩, hw, he⟩ := Option.map_eq_some_iff.1 hc0
      cases he
      exact writeNarrow_replays hw

theorem rot8_replays {op : Silmaril.X86.Ext.ShiftOp} {dst : Silmaril.X86.Ext8.RM8}
    {count : Silmaril.X86.Ext.Count} {s c : State} {m m' : Memory} {next : Word}
    (h : rot8Step op dst count s m next = .ok c m') :
    Replays (writeSet (if maskedCount count s = 0 then rm8Ev .load false dst s next
      else rm8Ev .rmw false dst s next)) m m' := by
  unfold rot8Step at h
  split at h
  · cases h
  · by_cases h0 : maskedCount count s = 0
    · simp only [h0, ite_true, Silmaril.X86.Ext.retire] at h ⊢
      cases h
      exact Replays.none m (writeSet_rm8Ev_load dst s next)
    · simp only [h0, ite_false] at h ⊢
      obtain ⟨c0, hc0⟩ := retire_ok h
      obtain ⟨⟨c1, m1⟩, hw, he⟩ := Option.map_eq_some_iff.1 hc0
      cases he
      exact rm8Write_replays hw

theorem carry8_replays {sub : Bool} {dst : Silmaril.X86.Ext8.RM8} {y : BitVec 8} {s c : State}
    {m m' : Memory} {next : Word} (h : carry8Step sub dst y s m next = .ok c m') :
    Replays (writeSet (rm8Ev .rmw false dst s next)) m m' := by
  unfold carry8Step at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨c0, hc0⟩ := retire_ok h
      obtain ⟨⟨c1, m1⟩, hw, he⟩ := Option.map_eq_some_iff.1 hc0
      cases he
      exact rm8Write_replays hw

theorem carry16_replays {sub : Bool} {dst : Silmaril.X86.Ext.RM} {y : BitVec 16} {s c : State}
    {m m' : Memory} {next : Word} (h : carry16Step sub dst y s m next = .ok c m') :
    Replays (writeSet (rmEv .rmw false 2 dst s next)) m m' := by
  unfold carry16Step at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨c0, hc0⟩ := retire_ok h
      obtain ⟨⟨c1, m1⟩, hw, he⟩ := Option.map_eq_some_iff.1 hc0
      cases he
      exact writeNarrow_replays hw

/-- The `Narrow9` forms change exactly their write set. -/
theorem narrow_replays {i : New} {s c : State} {m m' : Memory} {next : Word}
    (h : execNew i s m next = .ok c m') : Replays (writeSet (narrowAccesses i s next)) m m' := by
  cases i with
  | shift16 op dst count => exact shift16_replays h
  | rot8 op dst count => exact rot8_replays h
  | adc8 sub dst src => exact carry8_replays h
  | adc8R sub dst src =>
    simp only [execNew] at h
    split at h
    · cases h
    · have := carry8_replays h
      exact this.congr fun b => by
        simp only [narrowAccesses]
        exact ⟨fun hb => absurd hb (writeSet_rm8Ev_load src s next b),
          fun hb => by simp [rm8Ev, writeSet] at hb⟩
  | adc8A sub imm =>
    have := carry8_replays (by simpa only [execNew] using h)
    exact this.congr fun b => by simp [narrowAccesses, rm8Ev, writeSet]
  | adc8I sub dst imm => exact carry8_replays h
  | adc16 sub dst src => exact carry16_replays h
  | adc16R sub dst src =>
    simp only [execNew] at h
    split at h
    · cases h
    · have := carry16_replays h
      exact this.congr fun b => by
        simp only [narrowAccesses]
        exact ⟨fun hb => absurd hb (writeSet_rmEv_load 2 src s next b),
          fun hb => by simp [rmEv, writeSet] at hb⟩
  | adc16A sub imm =>
    have := carry16_replays (by simpa only [execNew] using h)
    exact this.congr fun b => by simp [narrowAccesses, rmEv, writeSet]
  | adc16I sub dst imm => exact carry16_replays h

end Narrow

/-! ## The families `MemEvent` covers -/

open Silmaril.X86.MemEvent (extView sse9View Local)

theorem replays_of_local {exec : Memory → Silmaril.X86.Ext.Result} {es : List Event}
    (hl : Local extView exec es) {m m' : Memory} {c : State}
    (h : exec m = .ok c m') : Replays (writeSet es) m m' :=
  Replays.of_patched (Silmaril.X86.MemEvent.Local.frame hl (a := c) (by rw [h]; rfl))

theorem keep_ok {x y : Silmaril.X86.Sse9.XState} {r : Silmaril.X86.Ext.Result}
    (h : Silmaril.X86.Str9FsX.keep x r = some y) : r = .ok y.m.core y.m.memory := by
  unfold Silmaril.X86.Str9FsX.keep at h
  cases r <;> simp [Silmaril.X86.Open.ofResult] at h
  subst h; rfl

/-- The `Str9Fs` new forms change exactly their write set. -/
theorem str9FsNew_replays {i : Silmaril.X86.Str9Fs.New} {s c : State} {m m' : Memory} {n : Nat}
    (h : Silmaril.X86.Str9Fs.execNew i s m n = .ok c m') :
    Replays (writeSet (str9FsNewAccesses i s n)) m m' := by
  cases i with
  | atomic i =>
    exact replays_of_local (Silmaril.X86.MemEvent.atomic9_execNew_local i s _) h
  | fs i mm =>
    simp only [Silmaril.X86.Str9Fs.execNew, Silmaril.X86.Str9Fs.execFs] at h
    cases he : Silmaril.X86.Ext9.exec i
        { s with fsBase := s.fsBase + mm.addr s (s.rip + BitVec.ofNat 64 n) } m n with
    | ok c1 m1 =>
      simp only [he, Silmaril.X86.Ext.Result.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact replays_of_local (Silmaril.X86.MemEvent.ext9_local i _ n) he
    | _ => simp [he] at h

/-! ## The dispatcher -/

/-- **Every instruction `Str9FsXN` executes has an extracted access list, and the step changed
exactly its write set** (kept the mapping list, changed no byte outside it, left it backed). -/
theorem step_acc {c : Core} {m : Memory} {y : Silmaril.X86.Sse9.XState}
    (h : Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ = some y) :
    ∃ es, accOf c m = some es ∧ Replays (writeSet es) m y.m.memory := by
  unfold Silmaril.X86.Str9FsXN.step at h
  unfold accOf
  simp only at h ⊢
  by_cases hu : Silmaril.X86.Ext8.fetch m c.core.rip.toNat = .inl .undecodable
  · simp only [hu] at h ⊢
    rcases h9 : Silmaril.X86.Ext9.fetchNew m c.core.rip.toNat with _ | _ | ⟨i, n⟩
    · simp only [h9] at h ⊢
      rcases hs : Silmaril.X86.Str9.fetchStr m c.core.rip.toNat with _ | _ | ⟨i, n⟩
      · simp only [hs] at h ⊢
        rcases hn : Silmaril.X86.Str9Fs.fetchNew m c.core.rip.toNat with _ | _ | ⟨i, n⟩
        · simp only [hn] at h ⊢
          rcases hx : Silmaril.X86.Sse9.fetchSse m c.core.rip.toNat with _ | _ | ⟨i, n⟩
          · simp only [hx] at h ⊢
            rcases hd : Silmaril.X86.Str9FsX.fetchStosd m c.core.rip.toNat with _ | _ | n
            · simp only [hd] at h ⊢
              rcases hw : Silmaril.X86.Narrow9.fetchNew m c.core.rip.toNat with _ | _ | ⟨i, n⟩
              · simp [hw] at h
              · simp [hw] at h
              · simp only [hw] at h ⊢
                exact ⟨_, rfl, narrow_replays (keep_ok h)⟩
            · simp [hd] at h
            · simp only [hd] at h ⊢
              exact ⟨_, rfl, execStosd_replays (keep_ok h)⟩
          · simp [hx] at h
          · simp only [hx] at h ⊢
            refine ⟨_, rfl, ?_⟩
            cases he : Silmaril.X86.Sse9.exec i c.core c.xmm m (c.core.rip + BitVec.ofNat 64 n) <;>
              simp [he, Silmaril.X86.Sse9.XResult.toOption] at h
            subst h
            exact Replays.of_patched (Silmaril.X86.MemEvent.Local.frame
              (Silmaril.X86.MemEvent.sse9_local i c.core c.xmm _) (by rw [he]; rfl))
        · simp [hn] at h
        · simp only [hn] at h ⊢
          exact ⟨_, rfl, str9FsNew_replays (keep_ok h)⟩
      · simp [hs] at h
      · simp only [hs] at h ⊢
        exact ⟨_, rfl, execStr_replays (keep_ok h)⟩
    · simp [h9] at h
    · simp only [h9] at h ⊢
      exact ⟨_, rfl, replays_of_local (Silmaril.X86.MemEvent.ext9_execNew_local i c.core _)
        (keep_ok h)⟩
  · split at h
    · rename_i heq; exact absurd heq hu
    split
    · rename_i heq; exact absurd heq hu
    obtain ⟨m1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨i, n, hf, -, -, hp⟩ := Silmaril.X86.MemEvent.open_step_sc h1
    exact ⟨_, by rw [hf]; rfl, Replays.of_patched hp⟩

/-! ## Plain steps of `mtX` -/

/-- **The dispatcher reduction.** A plain step of `mtX X` is either the thread-local
`arch_prctl (ARCH_SET_FS)` step (no access list, memory unchanged) or one `Str9FsXN`
instruction with access list `X.acc c m`: primitive calls, library steps, other system calls
and faults are not plain steps. -/
theorem plainOk_of_instr {γ : Type} {Ok : PlainCond} (X : Env γ)
    (hsys : ∀ t m, Ok t none m m)
    (hins : ∀ t (c : Core) m y, Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ = some y →
      Ok t (X.acc c m) m y.m.memory) :
    UIsa.PlainOk Ok (mtX X) := by
  intro t c m g s' es m' h
  simp only [mtX] at h
  unfold Silmaril.Process.Mt.X86.step at h
  split at h
  · split at h
    · obtain ⟨k, -, h⟩ := h; cases h
    · cases h
  · split at h
    · obtain ⟨r, -, h⟩ := h
      cases r with
      | none => cases h
      | some p => obtain ⟨_, _, _⟩ := p; cases h
    · split at h
      · obtain ⟨fl, h⟩ := h
        split at h
        · cases h; exact hsys t m
        · cases h
      · split at h
        · rename_i y hy
          cases h
          exact hins t c m y hy
        · cases h

theorem scOk_of_replays {t : Nat} {es : List Event} {m m' : Memory}
    (h : Replays (writeSet es) m m') : ScOk t (some es) m m' :=
  ⟨h.regions, fun _ he _ => by cases he; exact replay_eq h⟩

/-- **The extracted access lists meet `ScOk`.** -/
theorem plainOk_scOk {γ : Type} (X : Env γ) : UIsa.PlainOk ScOk (mtX X.withAcc) :=
  plainOk_of_instr _ (fun _ _ => ⟨rfl, fun _ h => by cases h⟩) fun _ _ _ _ hy => by
    obtain ⟨_, he, hr⟩ := step_acc hy
    show ScOk _ (accOf _ _) _ _
    rw [he]; exact scOk_of_replays hr

/-- With no access lists (every instruction a barrier), `ScOk` is the mapping list alone. -/
theorem plainOk_scOk_none {γ : Type} (X : Env γ) (hX : X.acc = fun _ _ => none) :
    UIsa.PlainOk ScOk (mtX X) :=
  plainOk_of_instr _ (fun _ _ => ⟨rfl, fun _ h => by cases h⟩) fun _ _ _ _ hy =>
    let ⟨_, _, hr⟩ := step_acc hy
    ⟨hr.regions, fun _ h => by rw [hX] at h; cases h⟩

/-! ## Locked accesses and fences are barriers -/

theorem atomic_locked (i : Silmaril.X86.Atomic9.New) (s : State) (next : Word) :
    ∀ e ∈ Silmaril.X86.MemEvent.atomic9NewAccesses i s next, e.locked = (Silmaril.X86.Atomic9.tag i).locked := by
  cases i <;> simp only [Silmaril.X86.MemEvent.atomic9NewAccesses, memEv, rmEv, rm8Ev] <;>
    (try split) <;> simp

theorem atomic_barrier (i : Silmaril.X86.Atomic9.New) (s : State) (next : Word)
    (hl : (Silmaril.X86.Atomic9.tag i).locked = true)
    (hne : Silmaril.X86.MemEvent.atomic9NewAccesses i s next ≠ []) :
    barrier (Silmaril.X86.MemEvent.atomic9NewAccesses i s next) = true := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  simp only [barrier, List.any_eq_true]
  exact ⟨e, he, by rw [atomic_locked i s next e he, hl]; rfl⟩

/-! ## Plain instructions are buffered -/

open Silmaril.X86.MemEvent (memEv pushEv popEv aluKind extAccesses ext8NewAccesses ext8Accesses
  ext9NewAccesses ext9Accesses sse9Accesses xrmEv)

theorem barrier_append (a b : List Event) : barrier (a ++ b) = (barrier a || barrier b) := by
  simp [barrier, List.any_append]

/-- The kind is a fence. -/
def fenceB : Silmaril.X86.MemEvent.Kind → Bool
  | .fence _ => true
  | _ => false

@[simp] theorem fenceB_load : fenceB .load = false := rfl
@[simp] theorem fenceB_store : fenceB .store = false := rfl
@[simp] theorem fenceB_rmw : fenceB .rmw = false := rfl
@[simp] theorem fenceB_aluKind (op : Silmaril.X86.AluOp) : fenceB (aluKind op) = false := by
  unfold aluKind; split <;> rfl

theorem barrier_rmEv {k : Silmaril.X86.MemEvent.Kind} (hk : fenceB k = false) (n : Nat)
    (op : Silmaril.X86.Ext.RM) (s : State) (next : Word) :
    barrier (rmEv k false n op s next) = false := by
  cases op <;> cases k <;> first | rfl | cases hk

theorem barrier_rm8Ev {k : Silmaril.X86.MemEvent.Kind} (hk : fenceB k = false)
    (op : Silmaril.X86.Ext8.RM8) (s : State) (next : Word) :
    barrier (rm8Ev k false op s next) = false := by
  cases op <;> cases k <;> first | rfl | cases hk

-- The simp set is shared by all constructors; each uses only part of it.
set_option linter.unusedSimpArgs false in
/-- Every `Ext`/`Ext8` instruction (the `Open.step` branch) is a plain, unlocked access list:
under `tso` its writes go to the store buffer. -/
theorem ext8_not_barrier (i : Silmaril.X86.Ext8.Instr) (s : State) (n : Nat) :
    barrier (ext8Accesses i s n) = false := by
  cases i with
  | base i =>
    cases i <;> simp only [ext8Accesses, extAccesses, barrier_append,
      barrier_rmEv fenceB_load, barrier_rmEv fenceB_store, barrier_rmEv fenceB_rmw,
      barrier_rmEv (fenceB_aluKind _), barrier_rm8Ev fenceB_load, barrier_rm8Ev fenceB_store,
      Bool.false_or] <;> rfl
  | new i =>
    cases i <;> simp only [ext8Accesses, ext8NewAccesses, barrier_rm8Ev fenceB_load,
      barrier_rm8Ev fenceB_store, barrier_rm8Ev fenceB_rmw, barrier_rm8Ev (fenceB_aluKind _)] <;>
      (try split) <;> first | rfl | simp only [barrier_rm8Ev fenceB_load, barrier_rm8Ev fenceB_rmw]

/-! ## Public forms -/

theorem step_acc_ww {c : Core} {m : Memory} {y : Silmaril.X86.Sse9.XState}
    (h : Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ = some y) :
    ∃ es, accOf c m = some es ∧ Memory.WritesWithin m y.m.memory (writeSet es) ∧
      overlay m (writesOf es y.m.memory) = y.m.memory :=
  let ⟨es, he, hr⟩ := step_acc h
  ⟨es, he, ⟨hr.regions, hr.outside⟩, replay_eq hr⟩

theorem acc_isSome {c : Core} {m : Memory}
    (h : (Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩).isSome) : (accOf c m).isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨es, he, -⟩ := step_acc hy
  rw [he]; rfl

end Silmaril.Proofs.Process.Mt.X86.Acc
