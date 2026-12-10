module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs
import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Execution

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Elf.Corpus.SqliteSelectConst Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (XCfg)
open Silmaril.X86 (Word)
open Silmaril.Formats.Sqlite.Vdbe.Boundary

private theorem replay_return {pcs : List Word} {n : Nat} {c d : XCfg Unit}
    (ok : replay (environment false) pcs c = some d)
    (fits : pcs.length ≤ n) (interior : callerReturn ∉ pcs)
    (ret : (observeCall d).returnPC = some callerReturn) : untilReturn n c = some d := by
  induction pcs generalizing c n with
  | nil =>
    cases Option.some.inj ok
    cases hc : getCore d with
    | none => simp [observeCall, hc] at ret
    | some core =>
      have pc : core.core.rip = callerReturn := by simpa [observeCall, hc] using ret
      rw [untilReturn.eq_def]
      simp [hc, pc]
  | cons pc pcs ih =>
    cases n with
    | zero => simp at fits
    | succ n =>
      simp only [List.mem_cons, not_or] at interior
      cases hc : getCore c with
      | none => simp [replay, hc] at ok
      | some core =>
        by_cases hp : core.core.rip = pc
        · cases tick : X86.exec1 (environment false) [0] c 0 with
          | none => simp [replay, hc, tick] at ok
          | some pair =>
            obtain ⟨next, tids⟩ := pair
            by_cases tidsOk : tids = [0]
            · have tail : replay (environment false) pcs next = some d := by
                simpa [replay, hc, hp, tick, tidsOk] using ok
              rw [untilReturn]
              simpa [hc, hp, Ne.symm interior.1, tick, tidsOk] using
                ih tail (by simpa using fits) interior.2
            · simp [replay, hc, tick, tidsOk] at ok
        · simp [replay, hc, hp] at ok

theorem edge_of_call {pcs : List Word} {c d : XCfg Unit} {e : Event}
    (ok : invoke pcs c = some d) (fits : pcs.length ≤ 294 ∧ callerReturn ∉ pcs)
    (ret : (observeCall d).returnPC = some callerReturn)
    (out : outcome (observeCall d) = some e) : Edge native c e d := by
  simp [Edge, native, replay_return ok fits.1 fits.2 ret, out]

private theorem return_replay {n : Nat} {c d : XCfg Unit} (ok : untilReturn n c = some d) :
    ∃ pcs, replay (environment false) pcs c = some d := by
  induction n generalizing c with
  | zero =>
    cases hc : getCore c with
    | none => simp [untilReturn, hc] at ok
    | some core =>
      by_cases hp : core.core.rip = callerReturn
      · exact ⟨[], by simpa [untilReturn, replay, hc, hp] using ok⟩
      · simp [untilReturn, hc, hp] at ok
  | succ n ih =>
    cases hc : getCore c with
    | none => simp [untilReturn, hc] at ok
    | some core =>
      by_cases hp : core.core.rip = callerReturn
      · exact ⟨[], by simpa [untilReturn, replay, hc, hp] using ok⟩
      · cases tick : X86.exec1 (environment false) [0] c 0 with
        | none => simp [untilReturn, hc, hp, tick] at ok
        | some pair =>
          obtain ⟨next, tids⟩ := pair
          by_cases tidsOk : tids = [0]
          · have tail : untilReturn n next = some d := by
              simpa [untilReturn, hc, hp, tick, tidsOk] using ok
            obtain ⟨pcs, run⟩ := ih tail
            exact ⟨core.core.rip :: pcs, by simp [replay, hc, tick, tidsOk, run]⟩
          · simp [untilReturn, hc, hp, tick, tidsOk] at ok

theorem native_sound {c d : XCfg Unit} {e : Event} (ok : Edge native c e d) :
    MtReach (X86.mtX (environment false)) sc Prim.table (Base.none Unit) (enter .stepRow c) d := by
  unfold Edge native at ok
  cases run : untilReturn 294 (enter .stepRow c) with
  | none => simp [run] at ok
  | some t =>
    cases ev : outcome (observeCall t) with
    | none => simp [run, ev] at ok
    | some f =>
      have eq : (f, t) = (e, d) := by simpa [run, ev] using ok
      cases eq
      obtain ⟨pcs, path⟩ := return_replay run
      exact (X86.run_sound (entry_cover _ _) (replay_schedule path)).1

theorem code_covered {pc : Word} (h : pc ∈ firstPCs ∨ pc ∈ nextPCs) :
    ∀ i < 15, ∃ span ∈ Image.text,
      span.address ≤ pc.toNat + i ∧ pc.toNat + i < span.address + span.width := by
  have member : pc ∈ Image.stepRowPCs ∨ pc ∈ Image.stepDonePCs := by
    simp only [firstPCs, nextPCs, List.mem_append] at h
    rcases h with (h | h) | (h | h)
    · exact .inl (List.mem_of_mem_take h)
    · exact .inl (List.mem_of_mem_drop h)
    · exact .inr (List.mem_of_mem_take h)
    · exact .inl (List.mem_of_mem_drop h)
  have ordinary : pthreadLock ∉ firstPCs ++ nextPCs ∧ pthreadUnlock ∉ firstPCs ++ nextPCs := by
    decide +kernel
  have windows := member.elim
    (replay_code_covered (fullMutex := false) (call := .stepRow))
    (replay_code_covered (fullMutex := false) (call := .stepDone))
  rcases windows with rfl | rfl | windows
  · exact (ordinary.1 (List.mem_append.mpr h)).elim
  · exact (ordinary.2 (List.mem_append.mpr h)).elim
  · exact windows

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
