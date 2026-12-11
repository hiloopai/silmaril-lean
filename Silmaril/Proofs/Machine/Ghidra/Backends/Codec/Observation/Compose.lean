module

public import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs
import Silmaril.Machine.Ghidra.Backends.Codec.Thms
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Observation.Frame
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Observation.Packet

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs

open Varint.Codec

private theorem find_other (pc : Nat) (h : pc ≠ 59) (xs : List Instr) :
    (xs.map (fun i => if i.pc = 59 then savedMask 59 else i)).find? (·.pc == pc) =
      xs.find? (·.pc == pc) := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases here : i.pc = 59
    · have no : (59 == pc) = false := by simp [Ne.symm h]
      simp only [here, ↓reduceIte, show (savedMask 59).pc = 59 from rfl, no, ih]
    · simp only [here, ↓reduceIte, ih]

private theorem step_eq (l : Layout) (pc : Nat) (t : Snapshot) (log : Array Event) :
    sourceStep savedCode l pc (withLog t log) =
      (sourceStep code l pc t).map
        (fun u => (u.1, update (pc == 59) t.2.events.size log u.2)) := by
  obtain ⟨r, s⟩ := t
  by_cases mask : pc = 59
  · subst pc
    exact mask_step 59 l r s log
  · simp only [sourceStep, savedCode, find_other pc mask, withLog,
      show (pc == 59) = false by simp [mask]]
    cases code.find? (·.pc == pc) with
    | none => rfl
    | some i => exact keep_step i l r s log

private theorem walk_eq (l : Layout) (n pc : Nat) (t : Snapshot) (log : Array Event) :
    let raw := walk (sourceStep code l) .exhausted n pc t
    projectFrom t.2.events.size log raw.result raw.trace =
      walk (sourceStep savedCode l) .exhausted n pc (withLog t log) := by
  induction n generalizing pc t log with
  | zero => rfl
  | succ n ih =>
    simp only [walk, step_eq]
    cases sourceStep code l pc t with
    | error e => rfl
    | ok u =>
      obtain ⟨dst, post⟩ := u
      cases dst with
      | none => rfl
      | some next =>
        simp only [Except.map, projectFrom]
        rw [ih]
        rfl

public theorem projected_eq (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    projected entry l x s n = source savedCode entry l x s n := by
  simp only [projected, source, call]
  split
  · exact walk_eq l n entry.pc (initial entry l x, s) s.events
  · rfl

public theorem unchanged (l : Layout) (pc : Nat) (t : Snapshot) (h : pc ≠ 59) :
    sourceStep savedCode l pc t = sourceStep code l pc t := by
  simp only [sourceStep, savedCode, find_other pc h]

private theorem cost {l : Layout} {pc : Nat} {s t : Snapshot} {dst : Option Nat}
    (h : sourceStep code l pc s = .ok (dst, t)) :
    let fresh := keep (pc == 59) s.2.events.size t.2.events
    t.2.events.size = s.2.events.size + fresh.size + (if pc = 59 then 3 else 0) ∧
      (pc ≠ 59 → t.2.events = s.2.events ++ fresh) := by
  by_cases mask : pc = 59
  · subst pc
    change ((rawMask 59).step l s.1 s.2).map unpack = .ok (dst, t) at h
    rw [raw_eq] at h
    simp only [maskOutcome] at h
    cases loc : region l s.2 .load (address s.1) 1 <;>
      simp [loc, bind, Except.bind, Except.map] at h
    cases byte : s.2.bytes[address s.1 - s.2.base]?.join <;>
      simp [byte, pure, Except.pure, unpack] at h
    obtain ⟨_, rfl⟩ := h
    simp [keep, maskEvents, Array.extract_append]
  · have eq := step_eq l pc s s.2.events
    change sourceStep savedCode l pc s = _ at eq
    rw [unchanged l pc s mask, h] at eq
    have log : t.2.events = s.2.events ++ keep (pc == 59) s.2.events.size t.2.events :=
      congrArg (fun u => u.2.2.events) (Except.ok.inj eq)
    exact ⟨by simpa [mask] using congrArg Array.size log, fun _ => log⟩

private theorem walk_trace (l : Layout) (n pc : Nat) (s : Snapshot) :
    let raw := walk (sourceStep code l) .exhausted n pc s
    (walk (sourceStep savedCode l) .exhausted n pc s).trace = raw.trace ↔ masks raw.trace = 0 := by
  induction n generalizing pc s with
  | zero => simp [walk, masks]
  | succ n ih =>
    have eq := step_eq l pc s s.2.events
    change sourceStep savedCode l pc s = _ at eq
    simp only [walk]
    cases hx : sourceStep code l pc s with
    | error => simp [eq, hx, Except.map, masks]
    | ok flow =>
      obtain ⟨dst, t⟩ := flow
      by_cases mask : pc = 59
      · have len := (cost hx).1
        have ne : update (pc == 59) s.2.events.size s.2.events t ≠ t := by
          intro e
          have sizes := congrArg (fun u : Snapshot => u.2.events.size) e
          simp only [update, withLog, Array.size_append, mask, ↓reduceIte] at len sizes
          omega
        subst pc
        cases dst <;> simp [eq, hx, Except.map, masks] at ne ⊢ <;> simp [ne]
      · rw [unchanged _ _ _ mask, hx]
        cases dst with
        | none => simp [masks, mask]
        | some dst => simpa [masks, List.countP_cons, mask] using ih dst t

public theorem raw_trace_iff (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    let raw := source code entry l x s n
    (source savedCode entry l x s n).trace = raw.trace ↔ masks raw.trace = 0 := by
  simp only [source, call]
  split
  · exact walk_trace _ _ _ _
  · simp [masks]

private theorem count_walk (l : Layout) (n pc : Nat) (s t : Snapshot)
    (h : (walk (sourceStep code l) .exhausted n pc s).result = .ok t) :
    let k := masks (walk (sourceStep code l) .exhausted n pc s).trace
    ∃ suffix : Array Event,
      (∀ log, (walk (sourceStep savedCode l) .exhausted n pc (withLog s log)).result =
        .ok (withLog t (log ++ suffix))) ∧
      t.2.events.size = s.2.events.size + suffix.size + 3 * k ∧
      (k = 0 → t.2.events = s.2.events ++ suffix) := by
  induction n generalizing pc s with
  | zero => contradiction
  | succ n ih =>
    simp only [walk, step_eq] at h ⊢
    cases hx : sourceStep code l pc s with
    | error _ => simp [hx] at h
    | ok flow =>
      obtain ⟨dst, u⟩ := flow
      let fresh := keep (pc == 59) s.2.events.size u.2.events
      obtain ⟨len, same⟩ := cost hx
      change u.2.events.size = s.2.events.size + fresh.size + _ at len
      cases dst with
      | none =>
        simp only [hx, Except.ok.injEq] at h
        subst t
        refine ⟨fresh, fun _ => rfl, ?_, ?_⟩
        · by_cases p : pc = 59 <;> simpa [masks, p] using len
        · intro no
          apply same
          rintro rfl
          simp [masks] at no
      | some dest =>
        simp only [hx] at h
        obtain ⟨suffix, eq, total, intact⟩ := ih dest u h
        refine ⟨fresh ++ suffix, ?_, ?_, ?_⟩
        · intro log
          change (walk (sourceStep savedCode l) .exhausted n dest
            (withLog u (log ++ fresh))).result = _
          rw [eq, Array.append_assoc]
        · simp only [masks, List.countP_cons, Array.size_append] at total ⊢
          by_cases p : pc = 59 <;> simp [p] at len ⊢ <;> omega
        · intro no
          simp only [masks, List.countP_cons] at no
          have ne : pc ≠ 59 := by rintro rfl; simp at no
          have rest : masks (walk (sourceStep code l) .exhausted n dest u).trace = 0 := by
            simpa [ne, masks] using no
          rw [intact rest, same ne, Array.append_assoc]

public theorem event_gap (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat)
    {t : Snapshot} (h : (source code entry l x s n).result = .ok t) :
    let k := masks (source code entry l x s n).trace
    ∃ suffix : Array Event,
      (source savedCode entry l x s n).result = .ok (withLog t (s.events ++ suffix)) ∧
      t.2.events.size = (s.events ++ suffix).size + 3 * k ∧
      (t.2.events = s.events ++ suffix ↔ k = 0) := by
  simp only [source, call] at h ⊢
  split
  · rename_i valid
    simp only [valid, ↓reduceIte] at h
    obtain ⟨suffix, eq, total, intact⟩ := count_walk _ _ _ _ _ h
    refine ⟨suffix, eq s.events, by simpa using total, ?_, intact⟩
    intro equal
    rw [equal, Array.size_append] at total
    dsimp only at total ⊢
    omega
  · simp_all

private theorem project_frames (before : Nat) (log : Array Event)
    (res : Except Fault Snapshot) (trace : List (Nat × Snapshot)) :
    frames (projectFrom before log res trace) = frames ⟨res, trace⟩ := by
  induction trace generalizing before log with
  | nil => cases res <;> rfl
  | cons row rest ih =>
    obtain ⟨pc, t⟩ := row
    let post := update (pc == 59) before log t
    have eq := ih t.2.events.size post.2.events
    exact congrArg (fun run : Run Fault Snapshot =>
      { run with trace := (pc, withLog t #[]) :: run.trace }) eq

public theorem same_frames (entry : Entry) (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    frames (source savedCode entry l x s n) = frames (source code entry l x s n) := by
  rw [← projected_eq]
  exact project_frames s.events.size s.events _ _

public theorem fault_iff (entry : Entry) (l : Layout) (x : UInt64) (s : State)
    (n : Nat) (e : Fault) :
    invoke savedCode entry l x s n = .error e ↔ invoke code entry l x s n = .error e := by
  rw [← source_result, ← source_result]
  have eq := congrArg Run.result (same_frames entry l x s n)
  simp only [frames, observe] at eq ⊢
  cases a : (source savedCode entry l x s n).result <;>
    cases b : (source code entry l x s n).result <;>
    simp_all [Except.map]

end Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs
