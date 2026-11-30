module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Thms
import Silmaril.Semantics.Brookes.Divergence.Thms

public section

noncomputable section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Contextual.Regression

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

private abbrev Γ : Ctx Unit SCType := .nil
private abbrev β : BoundCtx SCType 1 := .snoc .nil word

private def writeDerivation :
    Parallel.Derivation Instr Γ β (.op (.store false) (.bv 0) : LetParIter.Tm Unit Instr 1) unit :=
  .op .bv

private def seed : Parallel.Derivation Instr Γ β (.bv 0 : LetParIter.Tm Unit Instr 1) word := .bv

private def readBack : Parallel.Derivation Instr Γ (.snoc β word)
    (.inr (Parallel.Tier.iterHasCase rfl) (.op (.load true) .unit) : LetParIter.Tm Unit Instr 2)
    (coprod unit word) := .inr (.op .unit)

private def env : BoundDen β := (PUnit.unit, (1 : Nat))

private def reader := lower (.iter (h := rfl) seed readBack) PUnit.unit env
private def writer := lower writeDerivation PUnit.unit env

def source : Lowered (Unit × Unit) :=
  lower (.par writeDerivation (.iter (h := rfl) seed readBack)) PUnit.unit env

def target : Lowered (Unit × Unit) :=
  lower (.par writeDerivation (.iter (h := rfl) seed (.let₁ readBack LetParIter.Typing.newest)))
    PUnit.unit env

private theorem compared : source.MutuallySimulates target := by
  have eta : LoweringCongruent readBack (.let₁ readBack LetParIter.Typing.newest) :=
    fun γ ρ => (lower_letEta readBack γ ρ).symm
  exact ((LoweringCongruent.refl writeDerivation).par ((LoweringCongruent.refl seed).iter eta))
    PUnit.unit env

private def ready (feedback : Nat) : reader.Control := .inr ⟨feedback, .inl (.inr ⟨(), none⟩)⟩
private def startRound (feedback : Nat) : reader.Control := .inr ⟨feedback, .inl (.inl ())⟩
private def loaded (feedback wordValue : Nat) : reader.Control :=
  .inr ⟨feedback, .inl (.inr ⟨(), some wordValue⟩)⟩
private def returned (feedback wordValue : Nat) : reader.Control := .inr ⟨feedback, .inr ⟨wordValue, ()⟩⟩

private def writeReady : writer.Control := .inr ⟨(1 : Nat), none⟩
private def writeDone : writer.Control := .inr ⟨(1 : Nat), some ()⟩
private def oldStore : Store := state 0 none
private def newStore : Store := state 1 none

private theorem enter : reader.machine.Steps reader.entry .silent (startRound 1) :=
  ⟨rfl, rfl⟩

private theorem prepare (a : Nat) : reader.machine.Steps (startRound a) .silent (ready a) :=
  ⟨_, ⟨_, ⟨_, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private theorem readWord (a cell : Nat) :
    reader.machine.Steps (ready a) (.visible (state cell none, state cell none)) (loaded a cell) :=
  ⟨_, ⟨_, ⟨_, ⟨⟨(), some cell⟩, ⟨some cell, ⟨cell, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private theorem inject (a cell : Nat) :
    reader.machine.Steps (loaded a cell) .silent (returned a cell) :=
  ⟨_, ⟨_, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

private theorem feedback (a cell : Nat) :
    reader.machine.Steps (returned a cell) .silent (startRound cell) :=
  ⟨_, ⟨rfl, rfl⟩, rfl⟩

private theorem prepareWriter : writer.machine.Steps writer.entry .silent writeReady :=
  ⟨rfl, rfl⟩

private theorem writeWord : writer.machine.Steps writeReady (.visible (oldStore, newStore)) writeDone :=
  ⟨⟨(1 : Nat), some ()⟩, ⟨some (), ⟨(), rfl, rfl⟩, rfl⟩, rfl⟩

private theorem runReader {x y : reader.Control} {label : Label Store} (w : writer.Control)
    (step : reader.machine.Steps x label y) : source.machine.Steps (w, x) label (w, y) :=
  Machine.parallel_steps_iff.mpr (.inr ⟨step, rfl⟩)

private theorem runWriter {x y : writer.Control} {label : Label Store} (r : reader.Control)
    (step : writer.machine.Steps x label y) : source.machine.Steps (x, r) label (y, r) :=
  Machine.parallel_steps_iff.mpr (.inl ⟨step, rfl⟩)

private def cycleControl (n : Nat) : reader.Control :=
  match n % 4 with
  | 0 => startRound 1
  | 1 => ready 1
  | 2 => loaded 1 1
  | _ => returned 1 1

private def cycleLabel (n : Nat) : Label Store :=
  if n % 4 = 1 then .visible (newStore, newStore) else .silent

private theorem cycleStep (n : Nat) :
    reader.machine.Steps (cycleControl n) (cycleLabel n) (cycleControl (n + 1)) := by
  have phase : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases phase with h | h | h | h
  · have next : (n + 1) % 4 = 1 := by omega
    simpa only [cycleControl, cycleLabel, h, next, Nat.reduceEqDiff, ↓reduceIte] using prepare 1
  · have next : (n + 1) % 4 = 2 := by omega
    have step : reader.machine.Steps (ready 1) (.visible (newStore, newStore)) (loaded 1 1) :=
      readWord 1 1
    simpa only [cycleControl, cycleLabel, h, next, ↓reduceIte] using step
  · have next : (n + 1) % 4 = 3 := by omega
    simpa only [cycleControl, cycleLabel, h, next, Nat.reduceEqDiff, ↓reduceIte] using inject 1 1
  · have next : (n + 1) % 4 = 0 := by omega
    simpa only [cycleControl, cycleLabel, h, next, Nat.reduceEqDiff, ↓reduceIte] using feedback 1 1

private def cycle : source.machine.InfiniteRun (writeDone, startRound 1) newStore where
  control n := (writeDone, cycleControl n)
  store _ := newStore
  label := cycleLabel
  starts := rfl
  initialStore := rfl
  steps n := runReader writeDone (cycleStep n)
  realizes n := by
    by_cases h : n % 4 = 1 <;> simp [cycleLabel, h, Label.Realizes]

private theorem cycleProductive : cycle.Productive := by
  intro n
  exact ⟨4 * n + 1, by omega, (newStore, newStore), by
    change cycleLabel (4 * n + 1) = _
    have h : (4 * n + 1) % 4 = 1 := by omega
    simp [cycleLabel, h]⟩

private def prepend {x y : source.Control} {s t : Store} {label : Label Store}
    (step : source.machine.Steps x label y) (realizes : label.Realizes s t)
    (tail : {r : source.machine.InfiniteRun y t // r.Productive}) :
    {r : source.machine.InfiniteRun x s // r.Productive} := by
  let run : source.machine.InfiniteRun x s :=
    { control := fun | 0 => x | n + 1 => tail.val.control n
      store := fun | 0 => s | n + 1 => tail.val.store n
      label := fun | 0 => label | n + 1 => tail.val.label n
      starts := rfl
      initialStore := rfl
      steps := fun
        | 0 => by
          change source.machine.Steps x label (tail.val.control 0)
          rw [tail.val.starts]
          exact step
        | n + 1 => tail.val.steps n
      realizes := fun
        | 0 => by
          change label.Realizes s (tail.val.store 0)
          rw [tail.val.initialStore]
          exact realizes
        | n + 1 => tail.val.realizes n }
  refine ⟨run, fun n => ?_⟩
  obtain ⟨k, hk, edge, he⟩ := tail.property n
  exact ⟨k + 1, Nat.le_trans hk (Nat.le_succ _), edge, he⟩

private def racing : {r : source.machine.InfiniteRun source.entry oldStore // r.Productive} :=
  prepend (runReader writer.entry enter) rfl <|
  prepend (runReader writer.entry (prepare 1)) rfl <|
  prepend (runReader writer.entry (readWord 1 0)) rfl <|
  prepend (runWriter (loaded 1 0) prepareWriter) rfl <|
  prepend (runWriter (loaded 1 0) writeWord) rfl <|
  prepend (runReader writeDone (inject 1 0)) rfl <|
  prepend (runReader writeDone (feedback 1 0)) rfl <|
  prepend (runReader writeDone (prepare 0)) rfl <|
  prepend (runReader writeDone (readWord 0 1)) rfl <|
  prepend (runReader writeDone (inject 0 1)) rfl <|
  prepend (runReader writeDone (feedback 0 1)) rfl ⟨cycle, cycleProductive⟩

/-- A load of zero races with the write of one. Feedback then repeatedly loads
one. Adding the body eta continuation preserves this same literal prefix family. -/
theorem productive_racing_feedback :
    ∃ prefixes : Trace Store → Prop,
      source.machine.Productive source.entry (state 0 none) prefixes ∧
      target.machine.Productive target.entry (state 0 none) prefixes ∧
      prefixes [(state 0 none, state 0 none), (state 0 none, state 1 none), (state 1 none, state 1 none)] := by
  let prefixes := fun trace => ∃ n, racing.val.prefix n = trace
  have productive : source.machine.Productive source.entry oldStore prefixes :=
    ⟨racing.val, racing.property, fun _ => Iff.rfl⟩
  exact ⟨prefixes, productive, compared.observations.1.2.1 _ _ productive, ⟨9, rfl⟩⟩

end Silmaril.Isotope.BrookesLetParIter.Divergence.Contextual.Regression
