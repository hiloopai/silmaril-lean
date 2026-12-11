module

public import Silmaril.Proofs.Machine.SQLite.VirtualMachine.Writable.Safety

public import Silmaril.Semantics.Continuation.Thms

public section
namespace Silmaril.Proofs.Machine.SQLite.VirtualMachine.Writable
open Silmaril.Machine.SQLite.VirtualMachine.Writable

variable {F : Footprint} {c : Config} (s : Store)

private theorem relevant {t : TableId} {m : Mode} (h : F.allows (.table t m) = true) :
    F.relevant t = true := by
  cases m <;> simp [Footprint.relevant, h]

private theorem copy_frame (n a b : Nat) :
    Config.copyRegisters n a b (c.reframe F s) =
      (Config.copyRegisters n a b c).reframe F s := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih => exact ih (c := c.write b (c.registers a)) (a+1) (b+1)

private theorem set_frame (w : Store) (t : TableId) (rows : Rows)
    (h : F.relevant t = true) :
    (F.replace s w).set t rows = F.replace s (w.set t rows) := by
  funext i
  by_cases e : i = t <;> simp [Store.set, Footprint.replace, e, h]

private def liftResult (F : Footprint) (s : Store) :
    Except Fault (List Event × Config) → Except Fault (List Event × Config)
  | .error e => .error e
  | .ok (es,d) => .ok (es,d.reframe F s)

private theorem open_frame (cat : Catalog) (i r d : Nat) (m : Mode) :
    openCursor F cat (c.reframe F s) i r d m =
      liftResult F s (openCursor F cat c i r d m) := by
  unfold openCursor
  cases cat.resolve d r with
  | none => rfl
  | some t =>
    cases h : F.allows (.table t m) with
    | false => simp [h, liftResult]
    | true =>
      simp only [h, Bool.true_eq_false, ↓reduceIte, Config.reframe, Footprint.replace,
        relevant h]
      split <;> first | rfl | (split <;> rfl)

private theorem exec_frame (cat : Catalog) (instr : Instr) (inv : Inv F c) :
    exec F cat instr (c.reframe F s) = liftResult F s (exec F cat instr c) := by
  cases instr <;> simp only [exec] <;> try rfl
  case copy => rw [copy_frame]; rfl
  case openRead | openWrite => apply open_frame
  case halt | transaction | makeRecord | resultRow =>
    simp only [Config.reframe, Config.scalars]
    repeat' first | rfl | split
  case rewind i _ | next i _ | rowid i _ | newRowid i _ | seekRowid i _ _ | column i _ _ | insert i _ _ | delete i =>
    cases hc : c.cursors i with
    | none => simp only [currentRow, writeCursor, Config.reframe, hc, liftResult]
    | some cur =>
      simp only [currentRow, writeCursor, Config.reframe, hc]
      have ht := relevant (inv.cursors _ _ hc).1
      simp only [Footprint.replace, ht, ↓reduceIte]
      by_cases hm : cur.mode = .read <;> cases hw : c.working cur.table <;>
        (try simp only [hm, ↓reduceIte]) <;>
        repeat' first | rfl | (rw [set_frame s _ _ _ ht]; rfl) | split

private theorem step_frame (cat : Catalog) (code : RawProgram) (inv : Inv F c) :
    step F cat code (c.reframe F s) = liftResult F s (step F cat code c) := by
  unfold step
  rw [show (c.reframe F s).halted = c.halted from rfl,
    show (c.reframe F s).pc = c.pc from rfl]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact exec_frame s cat _ inv

theorem run_reframe (cat : Catalog) (code : RawProgram) (fuel : Nat) (inv : Inv F c) :
    run F cat code fuel (c.reframe F s) = (run F cat code fuel c).reframe F s := by
  induction fuel generalizing c with
  | zero =>
    rw [run, run, show (c.reframe F s).halted = c.halted from rfl]
    split <;> rfl
  | succ n ih =>
    rw [run, run]
    have hh : (c.reframe F s).halted = c.halted := rfl
    rw [hh]
    split
    · rfl
    · rw [step_frame s cat code inv]
      cases h : step F cat code c with
      | error => rfl
      | ok p =>
        obtain ⟨es,d⟩ := p
        have hi := (step_safe (fallbackSafe_none F) inv (step_ok h)).2
        simp only [liftResult, ih hi, Outcome.reframe]

theorem run_agree (cat : Catalog) (code : RawProgram) (fuel : Nat) {w : Store}
    (h : F.Agree w s) :
    run F cat code fuel (Config.initial s) =
      (run F cat code fuel (Config.initial w)).reframe F s := by
  have he : F.replace s w = s := by
    funext i
    unfold Footprint.replace
    split
    · apply h; assumption
    · rfl
  simpa only [Config.reframe, Config.initial, he] using
    run_reframe s cat code fuel (inv_initial F w)

open Silmaril.Semantics.Continuation

/-- Lift a reference statement contract for arbitrary event prefixes and stores.
The postcondition feeds the next statement directly via Triple.seq. Status is
discarded by runScript, so this rule alone does not certify success. -/
theorem script_triple (cat : Catalog) (fuel : Nat) (G : List Event → Store → Prop)
    (outside : Store) (code : RawProgram) (rest : List RawProgram)
    {P Q : List Event → Store → Prop}
    (contract : ∀ es w, P es w →
      let o := run F cat code fuel (Config.initial w)
      Q (es ++ o.events) o.config.committed) :
    Triple (ScriptState.goal F cat fuel G)
      (ScriptState.lift F outside (code :: rest) P)
      (ScriptState.lift F outside rest Q) := by
  rintro ⟨pending, es, actual⟩ ⟨rfl, frame, w, hp, agree⟩ k
  let o := run F cat code fuel (Config.initial w)
  let next := F.replace actual o.config.committed
  have hnext : ScriptState.lift F outside rest Q ⟨rest, es ++ o.events, next⟩ := by
    refine ⟨rfl, ?_, o.config.committed, contract es w hp, ?_⟩
    · intro i hi
      simpa [next, Footprint.replace, hi] using frame i hi
    · intro i hi
      simp [next, Footprint.replace, hi]
  have hr := run_agree actual cat code fuel agree
  simpa only [ScriptState.goal, runScript, hr, Outcome.reframe, Config.reframe,
    List.append_assoc, next, o] using k _ hnext

end Silmaril.Proofs.Machine.SQLite.VirtualMachine.Writable
