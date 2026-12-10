module

public import Silmaril.Machine.Block.Paths.Thms

/-! # A test ISA with two code banks, an independent suffix entry and a branch -/

@[expose] public section
namespace Silmaril.Machine.Block.Paths.Test

structure State where
  bank : Bool
  offset : Nat
  bit : Bool

inductive Inst where
  | flip
  | branch

inductive BlockId where
  | start
  | suffix

def src : BlockId → Source Nat Inst
  | .start => ⟨⟨0, .flip, 1⟩, []⟩
  | .suffix => ⟨⟨1, .flip, 1⟩, [⟨2, .branch, 1⟩]⟩

def whole : Source Nat Inst := ⟨(src .start).head, (src .suffix).code⟩

/-- Offset 1 can report a terminal after logging the attempted instruction. -/
def machine (interrupt : Option (Terminal State)) : ISA State (Bool × Nat) Nat Inst Nat State where
  pc s := (s.bank, s.offset)
  label := Prod.snd
  advance a n := (a.1, a.2 + n)
  image a := match a.2 with
    | 0 | 1 => some (.flip, 1)
    | 2 => some (.branch, 1)
    | _ => none
  step i n s es y := es = [s.offset] ∧ y = match i with
    | .flip => match s.offset, interrupt with
      | 1, some k => .error k
      | _, _ => .ok ⟨s.bank, s.offset + n, !s.bit⟩
    | .branch => .ok ⟨s.bank, if s.bit then 4 else 3, s.bit⟩

def graph : Region State Nat BlockId where
  support l := l < 3
  admit s := s.offset = 0 ∨ s.offset = 1
  route l := if l = 0 then .start else .suffix
  rank l := 1 - l

variable (i : Option (Terminal State)) (bank bit : Bool)

theorem wired : (machine i).Wired src graph := by
  rintro ⟨b, n, v⟩ (rfl | rfl) <;> cases i <;> cases v <;>
    simp [graph, src, Source.code, ISA.Valid, ISA.here, machine]

def run (i : Option (Terminal State)) :=
  (machine i).regions src (fun _ : Unit => graph) ()

private theorem complete (s : State) (hs : graph.admit s) (b : Source Nat Inst)
    (valid : (machine i).Valid (fun t => ¬ graph.support ((machine i).here t)) b.code s)
    (sub : ∀ o ∈ b.code, graph.support o.label) :
    run i s = sequence (machine i).occurrence b.code s := by
  funext es y
  simp only [run, ISA.regions, hs, true_and, ISA.region_composition (wired i) hs,
    ISA.block_first _ valid sub]

/-- Split and unsplit agree, including every terminal prefix. -/
theorem split :
    run i ⟨bank, 0, bit⟩ = sequence (machine i).occurrence whole.code ⟨bank, 0, bit⟩ := by
  apply complete i _ (.inl rfl)
  all_goals cases i <;> cases bit <;>
    simp [whole, graph, src, Source.code, ISA.Valid, ISA.here, machine]

theorem suffix : run i ⟨bank, 1, bit⟩ = (machine i).blocks src .suffix ⟨bank, 1, bit⟩ := by
  apply complete i _ (.inr rfl)
  all_goals cases i <;> cases bit <;>
    simp [graph, src, Source.code, ISA.Valid, ISA.here, machine]

variable (es : List Nat) (y : Outcome State State)

theorem branch : run none ⟨bank, 0, bit⟩ es y ↔
    es = [0, 1, 2] ∧ y = .ok ⟨bank, if bit then 4 else 3, bit⟩ := by
  rw [split]
  simp [whole, src, Source.code, sequence, seq, idle, ISA.occurrence, ISA.here, machine, and_comm]

theorem incoming : run none ⟨bank, 1, bit⟩ es y ↔
    es = [1, 2] ∧ y = .ok ⟨bank, if !bit then 4 else 3, !bit⟩ := by
  rw [suffix]
  simp [ISA.blocks, src, Source.code, sequence, seq, idle, ISA.occurrence, ISA.here, machine,
    and_comm]

theorem interrupted (k : Terminal State) : run (some k) ⟨bank, 0, bit⟩ es y ↔
    es = [0, 1] ∧ y = .error k := by
  rw [split]
  simp [whole, src, Source.code, sequence, seq, idle, ISA.occurrence, ISA.here, machine, and_comm]

example (k : Terminal State) :
    Trace.Runs (system (machine (some k)).here (machine (some k)).dispatch).step
      (.ok ⟨bank, 0, bit⟩) [0, 1] (.error k) :=
  ISA.regions_runs (rs := fun _ : Unit => graph) (id := ()) (wired (some k))
    ((interrupted bank bit _ _ k).mpr ⟨rfl, rfl⟩)

/-- Same abstract fallthrough label, wrong concrete bank. -/
example : ¬ ({ machine none with advance := fun a n => (!a.1, a.2 + n) }).Valid
    (fun _ => True) (src .suffix).code ⟨bank, 1, bit⟩ := by
  simp [src, Source.code, ISA.Valid, ISA.here, machine]

/-- Reject a mismatched decoded length. -/
example : ¬ (machine none).Valid (fun _ => True) [⟨0, .flip, 2⟩] ⟨bank, 0, bit⟩ := by
  simp [ISA.Valid, machine]

/-- Offset 2 would be an exit hidden inside the suffix, with reentry at 3 or 4. -/
example : ¬ (machine none).Wired src { graph with support := fun l => l ≠ 2 } := by
  intro h
  have sub := (h ⟨false, 1, false⟩ (.inr rfl)).1
  exact sub ⟨2, .branch, 1⟩ (by simp [src, Source.code, graph, ISA.here, machine]) rfl

/-- An internal transfer with no rank decrease fails the acyclic certificate. -/
example : ¬ (machine none).Wired src { graph with rank := fun _ => 0 } := by
  intro h
  have edge := (h ⟨false, 0, false⟩ (.inl rfl)).2
  simp [src, Source.code, graph, ISA.Valid, ISA.here, machine] at edge

end Silmaril.Machine.Block.Paths.Test

namespace Silmaril.Machine.Block.Paths.LoopTest

/-- Enter once at 0, then repeat 1,2. The second instruction of the loop
can instead fault, or have no rule at all if disabled. -/
def machine (emit enabled : Bool) : ISA Nat Nat Nat Nat Nat Unit where
  pc := id
  label := id
  advance := Nat.add
  image i := some (i, 1)
  step i _ _ es y := match i with
    | 0 => es = [7] ∧ y = .ok 1
    | 1 => es = (if emit then [1] else []) ∧ y = .ok 2
    | _ => enabled = true ∧
        ((es = (if emit then [2] else []) ∧ y = .ok 1) ∨ (es = [3] ∧ y = .error (.fault ())))

def source (split : Bool) (i : Nat) : Source Nat Nat :=
  ⟨⟨i, i, 1⟩, if i = 1 ∧ split = false then [⟨2, 2, 1⟩] else []⟩

def graph (split : Bool) : Region Nat Nat Nat where
  support i := i < 3
  admit i := i = 0 ∨ i = 1 ∨ (split = true ∧ i = 2)
  route := id
  rank _ := 0

variable (emit enabled split : Bool)

theorem closed : (machine emit enabled).Closed (source split) (graph split) := by
  rintro i (rfl | rfl | ⟨rfl, rfl⟩) <;> (try cases split) <;>
    simp [source, Source.code, graph, ISA.here, ISA.Valid, machine] <;> omega

theorem regroup :
    let M := machine emit enabled
    M.regions (source false) graph false 0 = M.regions (source true) graph true 0 ∧
    M.regionsBlocked (source false) graph false 0 = M.regionsBlocked (source true) graph true 0 ∧
    M.regionsInfinite (source false) graph false 0 = M.regionsInfinite (source true) graph true 0 :=
  ISA.regions_split (closed emit enabled false) (closed emit enabled true) (.inl rfl) (.inl rfl) rfl

def loop (emit : Bool) : Execution Nat Nat where
  state n := if n = 0 then 0 else 1
  events n := if n = 0 then [7] else if emit then [1, 2] else []

theorem repeats :
    let M := machine emit true
    Execution.Within M.here (graph false).support (M.routed (source false) (graph false)) 0
      (loop emit) := by
  refine ⟨rfl, fun n => ?_, fun n => ?_⟩
  · cases n <;> simp [loop, graph, machine, ISA.here]
  · cases n <;> cases emit <;>
      simp [loop, graph, ISA.routed, ISA.blocks, source, Source.code, sequence, seq, idle,
        ISA.occurrence, ISA.here, machine]

theorem silent :
    let M := machine false true
    ∃ pc, Execution.Within M.here (graph false).support M.dispatch 0 pc ∧ pc.SilentAfter [7] := by
  obtain ⟨pc, _, run, h⟩ := ISA.expand_infinite (closed false true false) (.inl rfl) (repeats false)
  exact ⟨pc, run, h.silent_iff.mp ⟨1, rfl, fun m hm => by simp [loop, show m ≠ 0 by omega]⟩⟩

theorem visible :
    let M := machine true true
    ∃ pc, Execution.Within M.here (graph false).support M.dispatch 0 pc ∧
      pc.InfinitelyVisible ∧ pc.prefixes = (loop true).prefixes := by
  obtain ⟨pc, _, run, h⟩ := ISA.expand_infinite (closed true true false) (.inl rfl) (repeats true)
  exact ⟨pc, run, h.visible_iff.mp (fun n => ⟨n + 1, by omega, by simp [loop]⟩), h.prefixes.symm⟩

/-- The same entry can also fault after a complete traversal. -/
theorem fault :
    (machine true true).regions (source false) graph false 0 [7, 1, 2, 1, 3] (.error (.fault ())) := by
  have run := repeats true
  refine ⟨.inl rfl, ?_⟩
  refine .step (es := [7]) (rest := [1, 2, 1, 3]) (t := Except.ok 1) (run.internal 0) (run.step 0) ?_
  refine .step (es := [1, 2]) (rest := [1, 3]) (t := Except.ok 1) (run.internal 1) (run.step 1) ?_
  refine .leave (run.internal 2) ?_ id
  simp [system, graph, ISA.routed, ISA.blocks, source, Source.code, sequence, seq, idle,
    ISA.occurrence, ISA.here, machine]

theorem blocked :
    (machine true false).regionsBlocked (source false) graph false 0 [7, 1] 2 := by
  apply (ISA.regionsBlocked_iff (closed true false false)).mpr
  refine ⟨.inl rfl, ?_, by simp [Semantics.Region.Stuck, system, ISA.dispatch, machine]⟩
  refine .step (es := [7]) (rest := [1]) (t := .ok 1) (show 0 < 3 by decide) ⟨rfl, rfl⟩ ?_
  refine .step (es := [1]) (rest := []) (t := .ok 2) (show 1 < 3 by decide) ⟨rfl, rfl⟩ ?_
  exact .refl (show 2 < 3 by decide)

/-- The disabled variant has no infinite alternative from the entry. -/
theorem disabled :
    let M := machine true false
    ¬ Semantics.Region.Diverges (system M.here M.dispatch) (inside (graph false).support) (.ok 0) := by
  dsimp only
  rw [Execution.diverges_iff]
  rintro ⟨pc, h⟩
  have a := h.step 0
  rw [h.start] at a
  have b := h.step 1
  rw [Except.ok.inj a.2] at b
  have c := h.step 2
  rw [Except.ok.inj b.2] at c
  exact Bool.false_ne_true c.1

end Silmaril.Machine.Block.Paths.LoopTest
