module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs
public import Silmaril.Process.Mt.X86.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Env XCfg)
open Silmaril.X86 (Word)

theorem replay_schedule {X : Env Unit} {pcs : List Word} {before after : XCfg Unit}
    (h : replay X pcs before = some after) :
    X86.run X (List.replicate pcs.length 0) (before, [0]) = some (after, [0]) := by
  induction pcs generalizing before with
  | nil =>
    have := Option.some.inj h
    subst after
    rfl
  | cons pc pcs ih =>
    cases hcore : getCore before with
    | none => simp [replay, hcore] at h
    | some core =>
      by_cases hpc : core.core.rip = pc
      · cases step : X86.exec1 X [0] before 0 with
        | none => simp [replay, hcore, step] at h
        | some out =>
          obtain ⟨next, tids⟩ := out
          by_cases htids : tids = [0]
          · subst tids
            have tail : replay X pcs next = some after := by
              simpa [replay, hcore, hpc, step] using h
            simpa [List.replicate_succ, X86.run, step] using ih tail
          · simp [replay, hcore, step, htids] at h
      · simp [replay, hcore, hpc] at h

theorem entry_cover (call : Call) (c : XCfg Unit) : X86.Cover [0] (enter call c) := by
  refine ⟨by simp, ?_⟩
  intro tid present
  by_cases same : tid = 0
  · simp [same]
  · simp [enter, thread, same] at present

private def covered (pc : Word) : Bool :=
  (pc == pthreadLock || pc == pthreadUnlock) ||
    (List.range 15).all (fun i => Image.text.any fun s =>
      s.address ≤ pc.toNat + i && pc.toNat + i < s.address + s.width)

private theorem listed_covered (call : Call) (fullMutex : Bool) :
    ((call.pcs fullMutex pthreadLock pthreadUnlock).all covered) = true := by
  cases call <;> cases fullMutex <;> decide +kernel

theorem replay_code_covered {fullMutex : Bool} {call : Call} {pc : Word}
    (member : pc ∈ call.pcs fullMutex pthreadLock pthreadUnlock) :
    pc = pthreadLock ∨ pc = pthreadUnlock ∨ ∀ i < 15, ∃ span ∈ Image.text,
      span.address ≤ pc.toNat + i ∧ pc.toNat + i < span.address + span.width := by
  have checked := List.all_eq_true.mp (listed_covered call fullMutex) pc member
  rcases Bool.or_eq_true_iff.mp checked with primitive | window
  · rcases Bool.or_eq_true_iff.mp primitive with lock | unlock
    · exact Or.inl (beq_iff_eq.mp lock)
    · exact Or.inr (Or.inl (beq_iff_eq.mp unlock))
  · refine Or.inr (Or.inr fun i hi => ?_)
    obtain ⟨s, hs, address⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp window i (List.mem_range.mpr hi))
    exact ⟨s, hs, by simpa using address⟩

theorem call_sound {fullMutex : Bool} {call : Call} {before after : XCfg Unit}
    (h : runCall fullMutex call before = some after) :
    MtReach (X86.mtX (environment fullMutex)) sc Prim.table (Base.none Unit)
      (enter call before) after :=
  (X86.run_sound (entry_cover call before) (replay_schedule h)).1

theorem frame_of_bytes {call : Call} {before after : Memory} (mapped : after.regions = before.regions)
    (bytes : call.frameBytes after = call.frameBytes before) :
    before.WritesWithin after (fun address => call.outside address = false) := by
  refine ⟨mapped, ?_⟩
  intro address outside
  have keep : call.outside address = true := by cases h : call.outside address <;> simp_all
  have equal := congrArg (fun m : ByteMemory => m[address]?) bytes
  have unfilter (x : Option Byte) : x.filter (fun _ => true) = x := by cases x <;> rfl
  simpa [Call.frameBytes, keep, unfilter] using equal

theorem query_sound {fullMutex : Bool} {k : Int32} {row column done : XCfg Unit}
    (execution : runQuery fullMutex k = some (row, column, done)) :
    MtReach (X86.mtX (environment fullMutex)) sc Prim.table (Base.none Unit)
        (enter .stepRow (initial fullMutex k)) row ∧
      MtReach (X86.mtX (environment fullMutex)) sc Prim.table (Base.none Unit)
        (enter .columnInt0 row) column ∧
      MtReach (X86.mtX (environment fullMutex)) sc Prim.table (Base.none Unit)
        (enter .stepDone column) done := by
  cases first : runCall fullMutex .stepRow (initial fullMutex k) with
  | none => simp [runQuery, first] at execution
  | some r =>
    cases second : runCall fullMutex .columnInt0 r with
    | none => simp [runQuery, first, second] at execution
    | some c =>
      cases third : runCall fullMutex .stepDone c with
      | none => simp [runQuery, first, second, third] at execution
      | some d =>
        have eq : (r, c, d) = (row, column, done) := by
          simpa [runQuery, first, second, third] using execution
        cases eq
        exact ⟨call_sound first, call_sound second, call_sound third⟩

theorem binary_completes {fullMutex : Bool} {k : Int32}
    (checked : observeQuery fullMutex k = some (expectedQuery k)) :
    BinaryCompletes fullMutex k := by
  cases run : runQuery fullMutex k with
  | none => simp [observeQuery, run] at checked
  | some output =>
    obtain ⟨row, column, done⟩ := output
    obtain ⟨first, second, third⟩ := query_sound run
    exact ⟨row, column, done, first, second, third, by simpa [observeQuery, run] using checked⟩

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
