module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Thms
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Regression
import Silmaril.Logic.BrookesSC.Concrete.Thms

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Regression

open Silmaril.Isotope.BrookesLetParIter.Regression
  (Γ β readOnceDerivation denote_readOnce writeDerivation denote_write)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

abbrev WordLoop := Machine Store (Option (Nat ⊕ Nat)) Nat

private def loadAgain (_ : Nat) : Round Store (Nat ⊕ Nat) :=
  (instruction (.load true) ()).map Sum.inr

def loadingLoop (input : Nat) : WordLoop :=
  evalIter (A := word) (B := word) (Round.pure input) loadAgain

def loadingBody : LetParIter.Tm Unit Instr 2 :=
  .inr (Parallel.Tier.iterHasCase rfl) (.op (.load true) .unit)

def loadingBodyDerivation : Parallel.Derivation Instr Γ (.snoc β word)
    loadingBody (coprod word word) :=
  .inr (.op .unit)

def loadingDerivation :
    Parallel.Derivation Instr Γ β (.iter rfl (.bv 0) loadingBody) word :=
  .iter .bv loadingBodyDerivation

set_option backward.isDefEq.respectTransparency false in
theorem loading_agrees (input : Nat) :
    (loadingLoop input).completed none =
      LetParIter.denote (ε := Bool) pairing loadingDerivation PUnit.unit (PUnit.unit, input) := by
  apply completed_denote_iter (A := word) (B := word)
    (.bv (i := 0)) loadingBodyDerivation _ _ (Round.pure input) loadAgain
  · exact Round.completed_pure input
  · intro x
    rw [loadAgain, Round.completed_map, instruction_completed, Behavior.mapResult_eq_bind]
    change _ = ((pure () : M Unit) >>= eval (.load true)) >>=
      fun a => pure (.inr a : Nat ⊕ Nat)
    rw [pure_bind]
    rfl

private theorem load_step (n : Nat) :
    (loadingLoop n).Steps (some (.inr n)) (.visible (state n none, state n none)) (some (.inr n)) :=
  ⟨.inr n, ⟨n, rfl, rfl⟩, rfl⟩

private def loadingRun (n : Nat) : (loadingLoop n).InfiniteRun none (state n none) where
  control
    | 0 => none
    | _ + 1 => some (.inr n)
  store _ := state n none
  label
    | 0 => .silent
    | _ + 1 => .visible (state n none, state n none)
  starts := rfl
  initialStore := rfl
  steps
    | 0 => ⟨n, ⟨rfl, rfl⟩, rfl⟩
    | _ + 1 => load_step n
  realizes
    | 0 => rfl
    | _ + 1 => rfl

theorem loading_productive (n : Nat) :
    (loadingLoop n).Productive none (state n none)
      (fun trace => ∃ k, trace = List.replicate k (state n none, state n none)) := by
  let run := loadingRun n
  have wordAt (k : Nat) : run.prefix (k + 1) =
      List.replicate k (state n none, state n none) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Machine.InfiniteRun.prefix, ih, List.replicate_succ']
      rfl
  refine ⟨run, fun k => ⟨k + 1, Nat.le_succ _, _, rfl⟩, fun trace => ?_⟩
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, wordAt k⟩
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k => exact ⟨k, wordAt k⟩

theorem loading_no_return (n : Nat) : (loadingLoop n).completed none = ⊥ := by
  change (Machine.iterate (Round.pure n) loadAgain).completed none = _
  rw [Machine.completed_iterate]
  have diverging : Behavior.iterate (fun x => (loadAgain x).completed) = ⊥ := by
    apply Behavior.iterate_inr_eq_bot
    intro x trace y
    rw [loadAgain, Round.completed_map (Sum.inr : Nat → Nat ⊕ Nat) (instruction (.load true) ())]
    rintro ⟨_, _, h⟩
    cases h
  rw [diverging]
  exact Behavior.bind_bot _

def silentLoop (input : Nat) : WordLoop :=
  evalIter (A := word) (B := word) (Round.pure input) (fun x => Round.pure (.inr x))

def silentBody : LetParIter.Tm Unit Instr 2 :=
  .inr (Parallel.Tier.iterHasCase rfl) (.bv 0)

def silentBodyDerivation : Parallel.Derivation Instr Γ (.snoc β word)
    silentBody (coprod word word) :=
  .inr .bv

def silentDerivation :
    Parallel.Derivation Instr Γ β (.iter rfl (.bv 0) silentBody) word :=
  .iter .bv silentBodyDerivation

set_option backward.isDefEq.respectTransparency false in
theorem silent_agrees (input : Nat) :
    (silentLoop input).completed none =
      LetParIter.denote (ε := Bool) pairing silentDerivation
        PUnit.unit (PUnit.unit, input) := by
  apply completed_denote_iter (A := word) (B := word)
    (.bv (i := 0)) silentBodyDerivation _ _ (Round.pure input) _
  · exact Round.completed_pure input
  · intro x
    rw [Round.completed_pure]
    change _ = (pure x : M Nat) >>= fun a => pure (.inr a : Nat ⊕ Nat)
    rw [pure_bind]
    rfl

theorem silent_diverges (n : Nat) : (silentLoop n).SilentDivergence none (state n none) [] := by
  let run : (silentLoop n).InfiniteRun none (state n none) :=
    { control := fun k => match k with | 0 => none | _ + 1 => some (.inr n)
      store := fun _ => state n none
      label := fun _ => .silent
      starts := rfl
      initialStore := rfl
      steps := fun k => match k with
        | 0 => ⟨n, ⟨rfl, rfl⟩, rfl⟩
        | _ + 1 => ⟨.inr n, ⟨rfl, rfl⟩, rfl⟩
      realizes := fun _ => rfl }
  exact ⟨run, 0, rfl, fun _ _ => rfl⟩

theorem silent_not_productive (n : Nat) (observed : Trace Store → Prop) :
    ¬(silentLoop n).Productive none (state n none) observed := by
  rintro ⟨run, plentiful, _⟩
  obtain ⟨k, _, edge, he⟩ := plentiful 0
  have hs := run.steps k
  rw [he] at hs
  cases hc : run.control k with
  | none =>
    rw [hc] at hs
    obtain ⟨_, ⟨bad, _⟩, _⟩ := hs
    cases bad
  | some c =>
    cases c with
    | inl _ => simp [hc, silentLoop, evalIter, Machine.Steps, Machine.iterate] at hs
    | inr _ =>
      rw [hc] at hs
      obtain ⟨_, ⟨bad, _⟩, _⟩ := hs
      cases bad

theorem silent_no_return (n : Nat) : (silentLoop n).completed none = ⊥ := by
  let body : Nat → Round Store (Nat ⊕ Nat) := fun x => Round.pure (.inr x)
  change (Machine.iterate (Round.pure n) body).completed none = _
  rw [Machine.completed_iterate]
  have diverging : Behavior.iterate (fun x => (body x).completed) = ⊥ := by
    apply Behavior.iterate_inr_eq_bot
    intro x trace y
    change ¬(Round.pure (.inr x : Nat ⊕ Nat) : Round Store _).completed.accepts trace (.inl y)
    rw [Round.completed_pure, Behavior.ret_accepts_iff]
    rintro ⟨_, h, _⟩
    cases h
  rw [diverging]
  exact Behavior.bind_bot _

/-- Equality in the finite model can identify a productive loop and a silent one. -/
theorem finite_equality_loses_productivity (n : Nat) :
    LetParIter.denote (ε := Bool) pairing loadingDerivation PUnit.unit (PUnit.unit, n) =
      LetParIter.denote (ε := Bool) pairing silentDerivation PUnit.unit (PUnit.unit, n) ∧
    ∃ observed, (loadingLoop n).Productive none (state n none) observed ∧
      ¬(silentLoop n).Productive none (state n none) observed := by
  constructor
  · rw [← loading_agrees, ← silent_agrees, loading_no_return, silent_no_return]
  · exact ⟨_, loading_productive n, silent_not_productive n _⟩

private def writingBranch := Machine.once (instruction (.store false) (1 : Nat))

set_option backward.isDefEq.respectTransparency false in
private theorem write_agrees : writingBranch.completed none =
    LetParIter.denote (ε := Bool) pairing writeDerivation PUnit.unit (PUnit.unit, (1 : Nat)) := by
  rw [writingBranch, Machine.completed_once, instruction_completed, denote_write]

def parallelLoop : Machine Store (Option (Nat ⊕ Nat) × Option Unit) (Nat × Unit) :=
  (loadingLoop 1).parallel writingBranch

abbrev before := state 0 none
abbrev after := state 1 none

private def parallelRun : parallelLoop.InfiniteRun (none, none) before where
  control
    | 0 => (none, none)
    | 1 => (none, some ())
    | _ + 2 => (some (.inr 1), some ())
  store
    | 0 => before
    | _ + 1 => after
  label
    | 0 => .visible (before, after)
    | 1 => .silent
    | _ + 2 => .visible (after, after)
  starts := rfl
  initialStore := rfl
  steps
    | 0 => Machine.parallel_steps_iff.mpr (.inr ⟨⟨(), rfl, rfl⟩, rfl⟩)
    | 1 => Machine.parallel_steps_iff.mpr (.inl ⟨⟨(1 : Nat), ⟨rfl, rfl⟩, rfl⟩, rfl⟩)
    | _ + 2 => Machine.parallel_steps_iff.mpr (.inl ⟨load_step 1, rfl⟩)
  realizes
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

/-- The writer performs its visible store and returns. The loop then reads
the new store forever. The closed path has a visible step after every bound. -/
theorem parallel_productive :
    parallelLoop.Productive (none, none) before
      (fun trace => trace = [] ∨
        ∃ k, trace = (before, after) :: List.replicate k (after, after)) := by
  have wordAt (k : Nat) : parallelRun.prefix (k + 2) =
      (before, after) :: List.replicate k (after, after) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Machine.InfiniteRun.prefix, ih, List.replicate_succ']
      rfl
  refine ⟨parallelRun, fun k => ⟨k + 2, Nat.le_add_right _ _, _, rfl⟩, fun trace => ?_⟩
  constructor
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 2, wordAt k⟩
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      cases k with
      | zero => exact Or.inr ⟨0, rfl⟩
      | succ k => exact Or.inr ⟨k, wordAt k⟩

theorem parallel_no_pair : parallelLoop.completed (none, none) = ⊥ := by
  apply Behavior.ext
  intro trace result
  constructor
  · rintro ⟨_, ⟨_, path⟩, _⟩
    obtain ⟨⟨raw, hr⟩, _⟩ := Machine.parallel_finishes path
    have hne : raw ≠ [] := by cases hr <;> simp
    have ha := Behavior.generate_accepts hne hr
    change ((loadingLoop 1).completed none).accepts raw result.1 at ha
    rw [loading_no_return] at ha
    exact ha
  · exact False.elim

set_option backward.isDefEq.respectTransparency false in
theorem parallel_agrees :
    parallelLoop.completed (none, none) =
      LetParIter.denote (ε := Bool) pairing (.par loadingDerivation writeDerivation)
        PUnit.unit (PUnit.unit, (1 : Nat)) :=
  completed_denote_par loadingDerivation writeDerivation _ _ _ _ none none (loading_agrees 1) write_agrees

private def returningLoad (_ : Unit) : Round Store (Nat ⊕ Unit) :=
  (instruction (.load true) ()).map Sum.inl

def readOnceLoop := evalIter (A := unit) (B := word) (Round.pure ()) returningLoad

set_option backward.isDefEq.respectTransparency false in
theorem read_once_agrees (input : Nat) :
    readOnceLoop.completed none =
      LetParIter.denote (ε := Bool) pairing readOnceDerivation PUnit.unit (PUnit.unit, input) := by
  rw [denote_readOnce]
  change (Machine.iterate (Round.pure ()) returningLoad).completed none = _
  rw [Machine.completed_iterate, Round.completed_pure, Behavior.ret_bind]
  rw [← congrFun (Behavior.iterate_unfold fun x => (returningLoad x).completed) ()]
  change (returningLoad ()).completed.bind _ = _
  rw [returningLoad, Round.completed_map, instruction_completed, Behavior.mapResult_eq_bind,
    Behavior.bind_assoc]
  simp only [Function.comp_apply, Behavior.ret_bind, Sum.elim_inl]
  exact Behavior.bind_ret _

/-- Construct a finite path through the new machine independently of the
finite agreement theorem. -/
theorem read_once_returns (n : Nat) :
    (readOnceLoop.completed none).completes (state n none) (state n none) n := by
  let s := state n none
  apply Behavior.completes_generate_iff.mpr
  refine ⟨[(s, s), (s, s), (s, s)], by simp, ?_, .cons (.cons (.cons (.nil _)))⟩
  exact .step (label := .silent) ⟨(), ⟨rfl, rfl⟩, rfl⟩ rfl
    (.step (label := .visible (s, s)) ⟨.inl n, ⟨n, rfl, rfl⟩, rfl⟩ rfl (.done rfl s))

set_option backward.isDefEq.respectTransparency false in
/-- The paired load can return the old word before the writer changes it. -/
theorem returning_parallel_reads_before_write :
    (((Machine.once (instruction (.store false) (1 : Nat))).parallel readOnceLoop).completed
      (none, none)).completes before after ((), (0 : Nat)) := by
  change ((writingBranch.parallel readOnceLoop).completed (none, none)).completes _ _ _
  have writeCompletes : (writingBranch.completed none).completes before after () := by
    rw [write_agrees, denote_write]
    exact (Logic.BrookesSC.Concrete.primitive_completes_iff (W := world)
      (.store false .scAtomic () (1 : Nat)) _ _ _).mpr rfl
  rw [Machine.completed_parallel]
  exact Behavior.parallel_completes_iff.mpr ⟨[(before, after)], [(before, before)],
    [(before, before), (before, after)], writeCompletes, read_once_returns 0,
    .right _ (.left _ .nil), .cons (.cons (.nil _))⟩

private abbrev held := state 0 (some false)

theorem held_acquire_no_behavior : (Machine.once (instruction (.acquire true) ())).NoBehavior
    none (state 0 (some false)) := by
  constructor
  · rintro ⟨t, a, h⟩
    rw [Machine.completed_once, instruction_completed (.acquire true) ()] at h
    exact acquire_held true false 0 t (by cases a; exact h)
  · rintro ⟨run⟩
    have hs := run.steps 0
    rw [run.starts] at hs
    obtain ⟨_, hs, _⟩ := hs
    have hr := run.realizes 0
    rw [run.initialStore] at hr
    cases he : run.label 0 with
    | silent => exact (he ▸ hs).elim
    | visible edge =>
      rw [he] at hr hs
      change edge = (held, run.store (0 + 1)) at hr
      subst edge
      change Silmaril.Logic.BrookesSC.Concrete.Store.step (.acquire true ()) held = some _ at hs
      cases hs

end Silmaril.Isotope.BrookesLetParIter.Divergence.Regression
