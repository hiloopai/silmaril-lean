module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.Loop
public import Silmaril.Wasm.Logic.Total.Thms
import Silmaril.Wasm.Logic.Instr.Thms

/-! # Peeling the terminating fuel check and decrement from any run -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics Abstract Logic.Hoare

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H}
  {mi : ModuleInst} {idx : FuncIdx} {x : BitVec 32} {f g : Frame}
  {es rest : List Admin} {vs : List Val} {c : Config H}

abbrev fuelFrame (mi : ModuleInst) (x : BitVec 32) := Frame.forCall mi [.i32 x] [i32]
abbrev decrement : Expr := [.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .sub, .localSet ⟨0⟩]
abbrev yes (idx : FuncIdx) := decrement ++ poll idx ⟨1⟩ ⟨1⟩
abbrev no : Expr := [.intConst .i32 0]
abbrev conditional (idx : FuncIdx) := Instr.if_ (.value i32) (yes idx) no
abbrev trip (idx : FuncIdx) := [Instr.localGet ⟨0⟩, conditional idx]
abbrev chosen (idx : FuncIdx) (x : BitVec 32) := if x = 0 then no else yes idx

private abbrev Pure (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (es : List Admin) (g : Frame) (vs : List Val) : Prop :=
  TWP P host s f es (fun t h o => t = s ∧ h = g ∧ o = .normal vs)

private theorem cut (h : Pure P host s f es g vs) (run : Steps P host ⟨s, f, es ++ rest⟩ c)
    (end_ : ∀ d, ¬ Step P host c d) : Steps P host ⟨s, g, vals vs ++ rest⟩ c := by
  obtain ⟨d, start, stuck, tail⟩ := steps_seq_split run end_
  rcases h.hwp.sound start with ⟨e, he⟩ | ⟨o, exit, ht, hg, rfl⟩
  · exact (stuck e he).elim
  change d.code = vals vs at exit
  rw [ht, hg, exit] at tail
  rcases tail with ⟨_, eq, run⟩ | ⟨eq, _⟩ | ⟨a, eq, _⟩ | rfl
  · exact eq ▸ run
  · cases resultInj (a := .values vs) (b := .trap) eq
  · cases resultInj (a := .values vs) (b := .throw a) eq
  · exact .refl

private theorem cutDiv (h : Pure P host s f es g vs) (run : Diverges P host ⟨s, f, es ++ rest⟩) :
    Diverges P host ⟨s, g, vals vs ++ rest⟩ := by
  rcases diverges_seq_split run with inside | ⟨⟨t, f', _⟩, ws, start, rfl, tail⟩
  · exact (twp_terminates h inside).elim
  obtain ⟨rfl, rfl, eq⟩ := h.hwp.sound_vals start
  cases eq
  exact tail

private theorem getFuel : Pure P host s (fuelFrame mi x) [.plain (.localGet ⟨0⟩)] (fuelFrame mi x) [.i32 x] := by
  apply Wp.localGet (m := .total) (us := []) (v := .i32 x) rfl
  exact Wp.of_vals (vs := [.i32 x]) ⟨rfl, rfl, rfl⟩

private theorem decFuel :
    Pure P host s (fuelFrame mi x) (expression decrement) (fuelFrame mi (x - 1)) [] := by
  apply Wp.localGet (m := .total) (us := []) (v := .i32 x) rfl
  apply Wp.intBinOp (us := []) (t := .i32) (z := (x - 1 : BitVec 32)) rfl
  apply Wp.localSet (us := []) (v := .i32 (x - 1))
  · exact Nat.zero_lt_succ 1
  exact Wp.of_vals (vs := []) ⟨rfl, rfl, rfl⟩

theorem liveFinite (run : Steps P host ⟨s, fuelFrame mi x, expression (yes idx)⟩ c)
    (end_ : ∀ d, ¬ Step P host c d) :
    Steps P host ⟨s, fuelFrame mi (x - 1), expression (poll idx ⟨1⟩ ⟨1⟩)⟩ c :=
  cut (rest := expression (poll idx ⟨1⟩ ⟨1⟩)) decFuel run end_

theorem liveInfinite (run : Diverges P host ⟨s, fuelFrame mi x, expression (yes idx)⟩) :
    Diverges P host ⟨s, fuelFrame mi (x - 1), expression (poll idx ⟨1⟩ ⟨1⟩)⟩ :=
  cutDiv (rest := expression (poll idx ⟨1⟩ ⟨1⟩)) decFuel run

private abbrev condCode (idx : FuncIdx) (x : BitVec 32) := vals [.i32 x] ++ [.plain (conditional idx)]
private abbrev blockCode (idx : FuncIdx) (x : BitVec 32) := [Admin.plain (.block (.value i32) (chosen idx x))]
private abbrev labelCode (idx : FuncIdx) (x : BitVec 32) := [Admin.label 1 [] (expression (chosen idx x))]

private theorem chooseStep (h : Step P host ⟨s, f, condCode idx x⟩ c) : c = ⟨s, f, blockCode idx x⟩ := by
  obtain ⟨ws, k, eq, rfl⟩ := h.if_vals_inv
  obtain ⟨rfl, he⟩ := (SingleThreaded.Det.append_singleton_inj (l₁ := [])).mp eq
  cases i32_inj he
  rfl

private theorem enterStep (h : Step P host ⟨s, f, blockCode idx x⟩ c) : c = ⟨s, f, labelCode idx x⟩ := by
  obtain ⟨_, ht, rfl⟩ := h.block_inv
  cases ht
  rfl

theorem fuelFinite {out : List Admin} (run : Steps P host ⟨s, fuelFrame mi x, expression (trip idx)⟩ c)
    (exit : LabelExit 0 (runBody idx) c.code out) :
    ∃ is, Steps P host ⟨s, fuelFrame mi x, expression (chosen idx x)⟩ ⟨c.store, c.frame, is⟩ ∧
      LabelExit 1 [] is c.code := by
  have stuck : ∀ d, ¬ Step P host c d := labelExit_stuck exit
  have guard := cut (rest := [.plain (conditional idx)]) getFuel run stuck
  rcases guard.cases_head with rfl | ⟨_, hc, guard⟩
  · by_cases hz : x = 0
    · subst x; exact (stuck _ .ifFalse).elim
    · exact (stuck _ (.ifTrue hz)).elim
  rw [chooseStep hc] at guard
  rcases guard.cases_head with rfl | ⟨_, hb, guard⟩
  · exact (stuck _ (.block (vs := []) (t₁ := []) (t₂ := [Validation.Ty.i32]) rfl rfl)).elim
  rw [enterStep hb] at guard
  obtain ⟨_, path⟩ := stepsN_of_steps guard
  obtain ⟨d, _, arm, _, ⟨rfl, _⟩ | ⟨_, _, hx, continuation⟩⟩ := stepsN_label_split path stuck
  · exact (noLabelExit exit).elim
  rw [← fromStuck hx.stuck_out (stepsN_steps continuation)]
  exact ⟨d.code, stepsN_steps arm, hx⟩

theorem fuelInfinite (run : Diverges P host ⟨s, fuelFrame mi x, expression (trip idx)⟩) :
    x ≠ 0 ∧ Diverges P host ⟨s, fuelFrame mi (x - 1), expression (poll idx ⟨1⟩ ⟨1⟩)⟩ := by
  have guard := cutDiv (rest := [.plain (conditional idx)]) getFuel run
  obtain ⟨_, hc, guard⟩ := guard.unfold
  rw [chooseStep hc] at guard
  obtain ⟨_, hb, guard⟩ := guard.unfold
  rw [enterStep hb] at guard
  rcases diverges_label_split guard with inside | ⟨_, _, _, hx, continuation⟩
  · by_cases hz : x = 0
    · rw [chosen, ite_eq_left hz] at inside
      obtain ⟨_, step, _⟩ := inside.unfold
      exact (Step.result_stuck (status 0) step).elim
    · rw [chosen, ite_eq_right hz] at inside
      exact ⟨hz, liveInfinite inside⟩
  · obtain ⟨_, step, _⟩ := continuation.unfold
    exact (hx.stuck_out _ step).elim

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
