module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Comparison
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Phases
public import Silmaril.Semantics.Brookes.Divergence.Thms
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
open Silmaril.Semantics.Brookes.Divergence

variable {B C X Y Z : Type} {p : Machine Store X B} {q : Machine Store Y B}

private theorem exactSteps {machine : Machine Store X B} {x x' : X} {label : Label Store}
    {r : Round Store Z} {f : Z → X} (h : machine.inspect x = .inr (r.map f)) :
    machine.Steps x label x' ↔ ∃ z, r.step label z ∧ f z = x' := by
  simp only [Machine.Steps, h, Round.map]

private theorem pureSteps {machine : Machine Store X B} {x next x' : X} {label : Label Store}
    (h : machine.inspect x = .inr (Round.pure next)) :
    machine.Steps x label x' ↔ label = .silent ∧ x' = next := by
  simp only [Machine.Steps, h, Round.pure]

public def Phases.comparison (phases : Phases p q) : Comparison p q where
  rel := phases.rel
  leftStep := by
    intro x y n label x' related step
    cases phases.inspect related with
    | returned b left _ => simp [Machine.Steps, left] at step
    | round r l r' left right next =>
      obtain ⟨z, hz, rfl⟩ := (exactSteps left).mp step
      obtain ⟨n', hr⟩ := next z
      exact ⟨y, r' z, n', Or.inl rfl, (exactSteps right).mpr ⟨z, hz, rfl⟩, hr⟩
    | dispatch y' right next =>
      have dispatch := (pureSteps right).mpr ⟨rfl, rfl⟩
      cases phases.inspect next with
      | returned b left _ => simp [Machine.Steps, left] at step
      | round r l r' left aligned next' =>
        obtain ⟨z, hz, rfl⟩ := (exactSteps left).mp step
        obtain ⟨n', hr⟩ := next' z
        exact ⟨y', r' z, n', Or.inr dispatch, (exactSteps aligned).mpr ⟨z, hz, rfl⟩, hr⟩
  rightStep := by
    intro x y n label y' related step
    cases phases.inspect related with
    | returned b _ right => simp [Machine.Steps, right] at step
    | round r l r' left right next =>
      obtain ⟨z, hz, rfl⟩ := (exactSteps right).mp step
      obtain ⟨n', hr⟩ := next z
      exact Or.inl ⟨l z, n', (exactSteps left).mpr ⟨z, hz, rfl⟩, hr⟩
    | dispatch z right next =>
      obtain ⟨rfl, rfl⟩ := (pureSteps right).mp step
      exact Or.inr ⟨rfl, 0, Nat.zero_lt_succ 0, next⟩
  leftReturn := by
    intro x y n b related returned
    cases phases.inspect related with
    | returned b left right => exact ⟨y, Or.inl rfl, right.trans (congrArg Sum.inl (Sum.inl.inj (left.symm.trans returned)))⟩
    | round r l r' left right _ => simp [left] at returned
    | dispatch y' right next =>
      have dispatch := (pureSteps right).mpr ⟨rfl, rfl⟩
      cases phases.inspect next with
      | returned b left aligned =>
        exact ⟨y', Or.inr dispatch, aligned.trans (congrArg Sum.inl (Sum.inl.inj (left.symm.trans returned)))⟩
      | round r l r' left right _ => simp [left] at returned
  rightReturn := by
    intro x y n b related returned
    cases phases.inspect related with
    | returned b left right => exact left.trans (congrArg Sum.inl (Sum.inl.inj (right.symm.trans returned)))
    | round r l r' left right _ => simp [right] at returned
    | dispatch y' right _ => simp [right] at returned

private theorem parallelReturn {U V D E : Type}
    {left : Machine Store U D} {right : Machine Store V E} {u : U} {v : V} {d : D} {e : E} :
    (left.parallel right).inspect (u, v) = .inl (d, e) ↔
      left.inspect u = .inl d ∧ right.inspect v = .inl e := by
  cases hl : left.inspect u <;> cases hr : right.inspect v <;> simp [Machine.parallel, hl, hr]

public def comparisonParLeft (cmp : Comparison p q) (peer : Machine Store Z C) :
    Comparison (p.parallel peer) (q.parallel peer) where
  rel x y n := cmp.rel x.1 y.1 n ∧ x.2 = y.2
  leftStep := by
    rintro ⟨x, s⟩ ⟨y, t⟩ n label ⟨x', s'⟩ ⟨related, same⟩ step
    change s = t at same
    subst t
    rcases Machine.parallel_steps_iff.mp step with ⟨localStep, unchanged⟩ | ⟨peerStep, unchanged⟩
    · change s' = s at unchanged
      subst s'
      obtain ⟨m, y', n', silent, matched, h⟩ := cmp.leftStep related localStep
      refine ⟨(m, s), (y', s), n', ?_, Machine.parallel_steps_iff.mpr (.inl ⟨matched, rfl⟩),
        h, rfl⟩
      rcases silent with rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Machine.parallel_steps_iff.mpr (.inl ⟨hs, rfl⟩))
    · change x' = x at unchanged
      subst x'
      exact ⟨(y, s), (y, s'), n, Or.inl rfl,
        Machine.parallel_steps_iff.mpr (.inr ⟨peerStep, rfl⟩), related, rfl⟩
  rightStep := by
    rintro ⟨x, s⟩ ⟨y, t⟩ n label ⟨y', t'⟩ ⟨related, same⟩ step
    change s = t at same
    subst t
    rcases Machine.parallel_steps_iff.mp step with ⟨localStep, unchanged⟩ | ⟨peerStep, unchanged⟩
    · change t' = s at unchanged
      subst t'
      rcases cmp.rightStep related localStep with ⟨x', n', hx, hr⟩ | ⟨hs, n', hn, hr⟩
      · exact Or.inl ⟨(x', s), n', Machine.parallel_steps_iff.mpr (.inl ⟨hx, rfl⟩), hr, rfl⟩
      · exact Or.inr ⟨hs, n', hn, hr, rfl⟩
    · change y' = y at unchanged
      subst y'
      exact Or.inl ⟨(x, t'), n, Machine.parallel_steps_iff.mpr (.inr ⟨peerStep, rfl⟩), related, rfl⟩
  leftReturn := by
    rintro ⟨x, s⟩ ⟨y, t⟩ n ⟨b, c⟩ ⟨related, same⟩ h
    change s = t at same
    subst t
    obtain ⟨hp, ht⟩ := parallelReturn.mp h
    obtain ⟨y', silent, hq⟩ := cmp.leftReturn related hp
    refine ⟨(y', s), ?_, parallelReturn.mpr ⟨hq, ht⟩⟩
    rcases silent with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr (Machine.parallel_steps_iff.mpr (.inl ⟨hs, rfl⟩))
  rightReturn := by
    rintro ⟨x, s⟩ ⟨y, t⟩ n ⟨b, c⟩ ⟨related, same⟩ h
    change s = t at same
    subst t
    obtain ⟨hq, ht⟩ := parallelReturn.mp h
    exact parallelReturn.mpr ⟨cmp.rightReturn related hq, ht⟩

public def comparisonParRight (cmp : Comparison p q) (peer : Machine Store Z C) :
    Comparison (peer.parallel p) (peer.parallel q) where
  rel x y n := cmp.rel x.2 y.2 n ∧ x.1 = y.1
  leftStep := by
    rintro ⟨s, x⟩ ⟨t, y⟩ n label ⟨s', x'⟩ ⟨related, same⟩ step
    change s = t at same
    subst t
    rcases Machine.parallel_steps_iff.mp step with ⟨peerStep, unchanged⟩ | ⟨localStep, unchanged⟩
    · change x' = x at unchanged
      subst x'
      exact ⟨(s, y), (s', y), n, Or.inl rfl,
        Machine.parallel_steps_iff.mpr (.inl ⟨peerStep, rfl⟩), related, rfl⟩
    · change s' = s at unchanged
      subst s'
      obtain ⟨m, y', n', silent, matched, h⟩ := cmp.leftStep related localStep
      refine ⟨(s, m), (s, y'), n', ?_, Machine.parallel_steps_iff.mpr (.inr ⟨matched, rfl⟩),
        h, rfl⟩
      rcases silent with rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Machine.parallel_steps_iff.mpr (.inr ⟨hs, rfl⟩))
  rightStep := by
    rintro ⟨s, x⟩ ⟨t, y⟩ n label ⟨t', y'⟩ ⟨related, same⟩ step
    change s = t at same
    subst t
    rcases Machine.parallel_steps_iff.mp step with ⟨peerStep, unchanged⟩ | ⟨localStep, unchanged⟩
    · change y' = y at unchanged
      subst y'
      exact Or.inl ⟨(t', x), n, Machine.parallel_steps_iff.mpr (.inl ⟨peerStep, rfl⟩), related, rfl⟩
    · change t' = s at unchanged
      subst t'
      rcases cmp.rightStep related localStep with ⟨x', n', hx, hr⟩ | ⟨hs, n', hn, hr⟩
      · exact Or.inl ⟨(s, x'), n', Machine.parallel_steps_iff.mpr (.inr ⟨hx, rfl⟩), hr, rfl⟩
      · exact Or.inr ⟨hs, n', hn, hr, rfl⟩
  leftReturn := by
    rintro ⟨s, x⟩ ⟨t, y⟩ n ⟨c, b⟩ ⟨related, same⟩ h
    change s = t at same
    subst t
    obtain ⟨ht, hp⟩ := parallelReturn.mp h
    obtain ⟨y', silent, hq⟩ := cmp.leftReturn related hp
    refine ⟨(s, y'), ?_, parallelReturn.mpr ⟨ht, hq⟩⟩
    rcases silent with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr (Machine.parallel_steps_iff.mpr (.inr ⟨hs, rfl⟩))
  rightReturn := by
    rintro ⟨s, x⟩ ⟨t, y⟩ n ⟨c, b⟩ ⟨related, same⟩ h
    change s = t at same
    subst t
    obtain ⟨ht, hq⟩ := parallelReturn.mp h
    exact parallelReturn.mpr ⟨ht, cmp.rightReturn related hq⟩

public theorem comparisonPlug {x : X} {y : Y}
    (related : Comparison.At (p := p) (q := q) x y) (ctx : ParallelContext Store B C) :
    Comparison.At (p := ctx.plug p) (q := ctx.plug q) (ctx.start x) (ctx.start y) := by
  induction ctx generalizing X Y with
  | hole => exact related
  | parLeft peer entry outer ih =>
    obtain ⟨cmp, h⟩ := related
    exact ih ⟨comparisonParLeft cmp peer, h, rfl⟩
  | parRight peer entry outer ih =>
    obtain ⟨cmp, h⟩ := related
    exact ih ⟨comparisonParRight cmp peer, h, rfl⟩

public theorem loop_bindLoop_comparison {A B : Type}
    (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    Compares (loop seed body) (bindLoop seed body) :=
  ⟨(bindPhases seed body).comparison, bindPhases_entry seed body⟩

public theorem loop_unfoldLoop_comparison {A B : Type}
    (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    Compares (loop seed body) (unfoldLoop seed body) :=
  ⟨(fixpointPhases seed body).comparison, fixpointPhases_entry seed body⟩

section Typed

open LetIter.ProofRelevant.Semantics
open LetParIter.Typing

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
  {A₀ B₀ : SCType}
  (da : Parallel.Derivation Instr Γ β a A₀)
  (db : Parallel.Derivation Instr Γ (.snoc β A₀) b (coprod B₀ A₀))
  (γ : CtxDen Γ) (ρ : BoundDen β)

public theorem iterBind_comparison_of
    (transport : ∀ saved current : value A₀,
      lower (underBinder (X := A₀) db) γ ((ρ, saved), current) = lower db γ (ρ, current)) :
    Compares (lower (folded da db) γ ρ) (lower (bound da db) γ ρ) := by
  rw [lower_bound_eq da db γ ρ transport]
  exact loop_bindLoop_comparison (lower da γ ρ) (fun current => lower db γ (ρ, current))

public theorem iterFixpoint_comparison_of
    (transport : ∀ saved first current : value A₀,
      lower (underBinder (X := A₀) (underBinder (X := A₀) db)) γ (((ρ, saved), first), current) =
        lower db γ (ρ, current)) :
    Compares (lower (folded da db) γ ρ) (lower (unfolded da db) γ ρ) := by
  rw [lower_unfolded_eq da db γ ρ transport]
  exact loop_unfoldLoop_comparison (lower da γ ρ) (fun current => lower db γ (ρ, current))

end Typed

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw
