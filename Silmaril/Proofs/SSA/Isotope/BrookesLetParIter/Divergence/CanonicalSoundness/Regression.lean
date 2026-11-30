module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Defs
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Regression
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Regression
import all Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Regression
import all Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Regression
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.ComparisonRegression

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness.Regression

open Silmaril.Isotope.BrookesLetParIter.Regression (Γ β readOnceDerivation writeDerivation)
open Silmaril.Semantics.Brookes.Divergence
open Silmaril.Semantics.Brookes

def writer (x : Nat) := lower writeDerivation PUnit.unit (PUnit.unit, x)

/-- With a writer on the left, an eta-wrapped returning reader can still read
zero before the peer stores one. -/
theorem eta_completes_with_writer :
    ((writer 1).parallel
      (lower (.let₁ readOnceDerivation LetParIter.Typing.newest) PUnit.unit
        (PUnit.unit, (1 : Nat)))).completed.completes (state 0 none) (state 1 none) ((), (0 : Nat)) := by
  let ctx : ParallelContext Store Nat (Unit × Nat) :=
    .parRight (writer 1).machine (writer 1).entry .hole
  have includes :=
    (parallelEquivalent (.letEta readOnceDerivation) PUnit.unit (PUnit.unit, (1 : Nat))).2 ctx
  exact includes.1 (trace := [(state 0 none, state 1 none)]) (result := ((), 0))
    Lowering.Regression.finite_return

private def loadSeed : Parallel.Derivation Instr Γ β (.bv 0 : LetParIter.Tm Unit Instr 1) word := .bv

private def loadBody : Parallel.Derivation Instr Γ (.snoc β word)
    (.inr LetParIter.hasCase (.op (.load true) .unit) : LetParIter.Tm Unit Instr 2)
    (coprod word word) := .inr (.op .unit)

def boundReader (x : Nat) :=
  lower (IterationLaw.bound loadSeed loadBody) PUnit.unit (PUnit.unit, x)

/-- A feedback reader with an explicit seed binder preserves the productive
prefix family of a schedule that keeps loading while the writer stays parked. -/
theorem iterBind_productive_with_writer (x : Nat) :
    let target := (boundReader x).parallel (writer x)
    ∃ prefixes : Trace Store → Prop,
      target.machine.Productive target.entry (state x none) prefixes ∧
        prefixes [(state x none, state x none)] := by
  obtain ⟨run, productive, first⟩ := Lowering.Regression.raw_infinite x
  let prefixes := fun trace => ∃ n, run.prefix n = trace
  let ctx : ParallelContext Store Nat (Nat × Unit) :=
    .parLeft (writer x).machine (writer x).entry .hole
  have includes := (parallelEquivalent (.iterBind loadSeed loadBody) PUnit.unit (PUnit.unit, x)).1 ctx
  exact ⟨prefixes, includes.2.1 _ _ ⟨run, productive, fun _ => Iff.rfl⟩, ⟨3, first⟩⟩

def nativeLoop : LetIter.LocallyNameless.Derivation Instr Native.Regression.Γ
    Native.Regression.β (.iter .unit (.inr .unit)) empty := .iter .unit (.inr .unit)

private def nativeLoopEta : LetIter.LocallyNameless.Derivation Instr Native.Regression.Γ
    Native.Regression.β (.let₁ (.iter .unit (.inr .unit)) (.bv 0)) empty := .let₁ nativeLoop .bv

/-- The imported native eta witness preserves empty-prefix silent divergence
of the canonical feedback loop from any initial store. -/
theorem native_eta_silent (s : Store) :
    let p := lower (LetParIter.derivation nativeLoop) PUnit.unit PUnit.unit
    p.machine.SilentDivergence p.entry s [] := by
  have equation : LetParIter.Equiv (⊥ : Bool) Native.Regression.Γ
      (LetParIter.derivation nativeLoopEta) (LetParIter.derivation nativeLoop) :=
    .native nativeLoopEta nativeLoop ⟨.letEta (LetParIter.nativeTyping nativeLoop)⟩
  let wrapped := lower (LetParIter.derivation nativeLoopEta) PUnit.unit PUnit.unit
  have bridge : Native.Regression.silentEta = wrapped :=
    lowerNative_nativeTyping nativeLoopEta PUnit.unit PUnit.unit
  have silent : wrapped.machine.SilentDivergence wrapped.entry s [] := by
    rw [← bridge]
    exact Native.Regression.eta_preserves_silent s
  exact (observations equation PUnit.unit PUnit.unit).1.2.2 s [] silent

end Silmaril.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness.Regression
