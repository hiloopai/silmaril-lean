module

public import Silmaril.Machine.BPF.CallSafety.Lookup
import Silmaril.Machine.BPF.MapBridge.Thms
import Silmaril.Machine.BPF.Extended.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.CallSafety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended
variable {m : Maps.State} {cpu : Nat} {req : MapBridge.Request}

private theorem key_bytes {mem : Memory} {v : Word} {n : Nat} (h : Region mem v n) :
    ∃ k, MapBridge.readBytes mem v n = some k := by
  simp only [MapBridge.readBytes, guard, ite_eq_left h.bound, pure_bind]
  generalize hx : List.range n = xs
  have sub : ∀ i ∈ xs, i < n := by simp [← hx]
  clear hx
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons i xs ih =>
    obtain ⟨b, hb⟩ := h.readable i (sub i (.head _))
    obtain ⟨rest, hr⟩ := ih fun j hj => sub j (.tail i hj)
    have first : mem.readByte? (v.toNat + i) = some (UInt8.ofBitVec b) := by
      simp [Memory.readByte?, hb]
    exact ⟨UInt8.ofBitVec b :: rest, by simp [first, hr]⟩

private theorem stored {rows : Maps.Table Maps.Slots} {k : Maps.Bytes} {vs : Maps.Slots}
    (get : Maps.Table.get rows k = some vs) : (k, vs) ∈ rows := by
  induction rows with
  | nil => contradiction
  | cons row rows ih =>
    obtain ⟨key, values⟩ := row
    simp only [Maps.Table.get] at get
    split at get
    · cases get; subst key; exact .head _
    · exact .tail _ (ih get)

private theorem value_length (ready : lookupReady m cpu) {p : Maps.ValueRef} {v : Maps.Bytes}
    (read : p.read m = some v) : v.length = m.width := by
  obtain ⟨vs, view, lane⟩ := Option.bind_eq_some_iff.mp read
  have member := List.mem_of_getElem? lane
  unfold Maps.State.view at view
  split at view
  · contradiction
  split at view
  · rename_i values get
    cases view
    have rows := (Bool.and_eq_true_iff.mp ready).2
    have sizes := List.all_eq_true.mp rows _ (stored get)
    exact eq_of_beq (List.all_eq_true.mp sizes _ member)
  · split at view
    · cases view
      simp [Maps.State.zeroSlots] at member
      simp [member.2]
    · contradiction

private theorem borrowed (w : MapBridge.World) (v : Maps.Bytes) (size : v.length = w.shared.width) :
    Region (MapBridge.expose w w.shared v).memory MapBridge.address w.shared.width := by
  refine ⟨by decide, by decide, ?_, .inr (by decide), ?_⟩
  · have bound : w.shared.width < 2^32 := w.shared.spec.valueSize.toNat_lt_size
    have base : MapBridge.address.toNat = 2^33 := by decide
    omega
  intro i hi
  have hx := (MapBridge.exposed_byte w w.shared v i hi).1
  rw [List.getElem?_eq_getElem (by omega)] at hx
  obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp hx
  exact ⟨b, hb⟩

private theorem frame (w : MapBridge.World) (v : Maps.Bytes) (i : Nat) (hi : inStack i) :
    (MapBridge.expose w w.shared v).memory i = w.memory i := by
  apply MapBridge.exposed_frame
  have lo : frameBase 0 + frameSize ≤ MapBridge.base := by decide
  have := of_decide_eq_true hi
  omega

theorem lookup_returns (ready : lookupReady m cpu) (same : req.world.shared = m)
    (permitted : Permitted (lookupPolicy m) req) :
    ∃ v w, MapBridge.oracle cpu req = .returned v w ∧ w.shared = m ∧
      (lookupSig m).allows req (.returned v w) := by
  subst m
  obtain ⟨sig, bound, args⟩ := permitted
  simp [lookupPolicy] at bound
  obtain ⟨ht, rfl⟩ := bound
  have config := (Bool.and_eq_true_iff.mp ready).1
  obtain ⟨hc, family⟩ := Bool.and_eq_true_iff.mp config
  have cpuOk := of_decide_eq_true hc
  have seq : req.world.shared.spec.isSequence = false := by
    simp [Maps.Spec.isHash, Maps.Spec.isArray] at family
    rcases family with (h | h) | (h | h) <;> simp [Maps.Spec.isSequence, h]
  obtain ⟨handle, h1, rfl⟩ := args (0, .exact MapBridge.handle) (.head _)
  obtain ⟨addr, h2, span⟩ := args (1, .region req.world.shared.spec.keySize.toNat) (.tail _ (.head _))
  obtain ⟨key, hk⟩ := key_bytes span
  have hd : MapBridge.decodeCall req = some (.lookup key) := by
    simp [MapBridge.decodeCall, guard, ht, family, h1, h2, hk]
  cases read : (Maps.ValueRef.mk key (MapBridge.lane req.world.shared cpu)).read req.world.shared with
  | some v =>
    exact ⟨_, _, MapBridge.lookup_effect cpu req key v cpuOk seq hd read, rfl,
      .inr (borrowed req.world v (value_length ready read)), frame req.world v⟩
  | none =>
    refine ⟨0, MapBridge.expose req.world req.world.shared [], ?_, rfl, .inl rfl, frame req.world []⟩
    unfold MapBridge.lane at read
    simp [MapBridge.oracle, hd, Maps.State.helper, Nat.not_le.mpr cpuOk, seq, Maps.State.pointer,
      read, MapBridge.respond, pure, Except.pure]

theorem lookup_contract (ready : lookupReady m cpu) :
    Contract (lookupPolicy m) (lookupEnv m cpu) := by
  rintro req reply sig ⟨same, rfl⟩ bound args
  obtain ⟨v, w, returned, _, allowed⟩ := lookup_returns ready same ⟨sig, bound, args⟩
  simp [lookupPolicy] at bound
  rw [returned, ← bound.2]
  exact allowed

variable {cfg : Config} {p : Program Imm KfuncId}

private theorem next_shared (ready : lookupReady m cpu) {s t : State Maps.State}
    (same : s.world.shared = m)
    (perm : ∀ req, dispatch cfg p s = .call req → Permitted (lookupPolicy m) req)
    (edge : Step cfg p (lookupEnv m cpu) s (.next t)) : t.world.shared = m := by
  cases hf : fetch p s.pc with
  | none => cases (step_badPC hf _).mp edge
  | some insn =>
    cases insn with
    | core i =>
      have keep := (coreStep_preserves cfg i s).1
      rw [← (step_core hf _).mp edge] at keep
      exact keep.trans same
    | helper id | kfunc id =>
      simp only [Step, dispatch, hf] at edge
      obtain ⟨reply, ⟨shared, rfl⟩, eq⟩ := edge
      obtain ⟨v, w, returned, kept, _⟩ := lookup_returns ready shared (perm _ (by simp [dispatch, hf]))
      rw [returned] at eq
      cases eq
      exact kept

theorem lookup_follows (ready : lookupReady m cpu)
    (safe : Verifier.Safe (system (lookupPolicy m) cfg p (lookupEnv m cpu)))
    (n : Nat) (s : State Maps.State)
    (reach : Verifier.Reach (system (lookupPolicy m) cfg p (lookupEnv m cpu)) s)
    (same : s.world.shared = m) :
    Follows cfg p (lookupEnv m cpu) (MapBridge.driver cpu) n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    have admits : Admits cfg p (lookupEnv m cpu) (MapBridge.driver cpu 0) s := by
      cases hf : fetch p s.pc with
      | none => simp [Admits, dispatch, hf]
      | some i => cases i <;> simp [Admits, dispatch, hf, MapBridge.driver, lookupEnv, request, same]
    refine ⟨admits, ?_⟩
    cases eq : step cfg p (MapBridge.driver cpu 0) s with
    | stop => trivial
    | next t =>
      have edge := (step_iff _).mpr ⟨_, admits, eq⟩
      exact ih t (.next reach edge) (next_shared ready same (safe s reach).1 edge)

theorem lookup_noFailure (ready : lookupReady m cpu) {e : Fault} {t : State Maps.State} :
    ¬ ExternalFailure (lookupPolicy m) cfg p (lookupEnv m cpu) e t := by
  rintro ⟨_, req, _, permitted, same, failed⟩
  obtain ⟨v, w, returned, _⟩ := lookup_returns ready same permitted
  cases failed.trans returned

end Silmaril.Proofs.Machine.BPF.CallSafety
