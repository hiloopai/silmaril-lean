module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context (allocation_step)
open Example18.OpenCall.Context.Coherent
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible SlotRelated)
open Example18.OpenCall.Context.Coherent.Pool.Growing

/-- Closed memory-free code for parent continuations and newly born peers. -/
inductive Code : Source.Expr → Prop
  | result (r : Source.Result) : Code r.toExpr
  | discard (r : Source.Result) {tail : Source.Expr} : Code tail → Code (seq r.toExpr tail)

/-- A finite sequence of source-only result discards ends at the
certified result without modifying shared state. -/
inductive Returns (v : Source.Result) : Source.Expr → Prop
  | result : Returns v v.toExpr
  | discard (r : Source.Result) {tail : Source.Expr} :
      Returns v tail → Returns v (seq r.toExpr tail)

private inductive Pair : Source.Expr → Source.Expr → Prop
  | same {e} : Code e → Pair e e
  | delayed {v e} : Returns v e → Pair v.toExpr e

variable {target source : Program}

private def RelatedExpr (_ : Nat) (t s : Config) : Prop := Pair t.1 s.1

private theorem next {r : Nat} {t s out : Config} (held : RelatedExpr r t s)
    (actual : Edge target t out) :
    ∃ n r' back, Trace source n s back ∧ (n = 0 → r' < r) ∧ RelatedExpr r' out back ∧
      out.2 = t.2 ∧ back.2 = s.2 := by
  obtain ⟨a, t⟩ := t
  obtain ⟨b, s⟩ := s
  obtain ⟨out, state⟩ := out
  change Pair a b at held
  cases held with
  | @delayed v e _ =>
    have bad := Entry.Scheduled.running_primitive actual
    cases v <;> cases bad
  | same code =>
    cases code with
    | result result =>
      have bad := Entry.Scheduled.running_primitive actual
      cases result <;> cases bad
    | @discard result tail held =>
      have edge := bind_edge (program := target) none result tail t
      have same : (tail, t) = (out, state) := Entry.Scheduled.primitive_unique edge actual
      obtain ⟨atOut, atState⟩ := Prod.mk.inj same
      subst out
      subst state
      have replay := allocation_step (bind_edge (program := source) none result tail s)
      exact ⟨1, r, (tail, s), ⟨tail, s, replay, rfl, rfl⟩, nofun, .same held, rfl, rfl⟩

private theorem completion {source : Program} {v : Source.Result} {e : Source.Expr}
    (held : Returns v e) (s : Sparse.State) :
    ∃ n, Trace source n (e, s) (v.toExpr, s) := by
  induction held with
  | result => exact ⟨0, rfl, rfl⟩
  | @discard r tail _ ih =>
    obtain ⟨n, trace⟩ := ih
    exact ⟨n + 1, tail, s, allocation_step (bind_edge none r tail s), trace⟩

private theorem finish {r : Nat} {t s : Config} {v : Source.Result}
    (held : RelatedExpr r t s) (ready : t.1.toResult = some v) :
    ∃ n w back, Trace source n s (w.toExpr, back) ∧ True ∧ v = w ∧ t.2 = t.2 ∧ back = s.2 := by
  obtain ⟨a, t⟩ := t
  obtain ⟨b, s⟩ := s
  change Pair a b at held
  change a.toResult = some v at ready
  cases held with
  | same _ =>
    have closed : a = v.toExpr := by cases a <;> cases ready <;> rfl
    exact ⟨0, v, s, ⟨closed, rfl⟩, trivial, rfl, rfl, rfl⟩
  | @delayed r _ body =>
    have equal : r = v := Option.some.inj ((show r.toExpr.toResult = some r by cases r <;> rfl).symm.trans ready)
    subst v
    obtain ⟨n, replay⟩ := completion body s
    exact ⟨n, r, s, replay, trivial, rfl, rfl, rfl⟩

private def componentWith (effect : Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop)
    (unchanged : ∀ t s, effect t s t s) : Component target source Eq where
  world _ _ := True
  sim := {
    related := RelatedExpr
    state := fun _ => trivial
    finish := by
      intro _ _ _ _ held ready
      obtain ⟨n, w, back, trace, world, result, _, _⟩ := finish held ready
      exact ⟨w, n, back, trace, world, result⟩
    ready := by
      rintro _ ⟨a, t⟩ ⟨b, s⟩ held running
      change Pair a b at held
      change a.toResult = none at running
      cases held with
      | @delayed r _ _ => cases r <;> cases running
      | same code =>
        cases code with
        | result r => cases r <;> cases running
        | @discard r tail _ => exact ⟨(tail, t), allocation_step (bind_edge none r tail _)⟩
    advance := by
      intro _ _ _ _ held actual
      obtain ⟨n, r, back, run, rank, state, _, _⟩ := next held actual
      exact ⟨n, r, back, run, rank, state⟩ }
  effect := effect
  advance := by
    intro _ t s _ held actual
    obtain ⟨n, rank, back, trace, smaller, later, sameT, sameS⟩ := next held actual
    exact ⟨n, rank, back, trace, smaller, later, sameT.symm ▸ sameS.symm ▸ unchanged t.2 s.2⟩
  finish := by
    intro rank t s _ held ready
    obtain ⟨n, w, back, trace, world, seen, _, same⟩ := finish (r := rank) held ready
    exact ⟨n, w, back, trace, world, seen, same.symm ▸ unchanged t.2 s.2⟩

private def component : Component target source Eq :=
  componentWith (fun t s t' s' => t' = t ∧ s' = s) fun _ _ => ⟨rfl, rfl⟩

/-- All indices use the checked administrative code relation. An ambient
effect can also account for local replay performed by the fork certificate. -/
def withEffects (effects : Nat → Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop)
    (unchanged : ∀ i t s, effects i t s t s) (i : Nat) : Component target source Eq :=
  componentWith (effects i) (unchanged i)

theorem withEffects_compatible
    (effects : Nat → Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop)
    (unchanged : ∀ i t s, effects i t s t s) : Compatible (withEffects (target := target) (source := source) effects unchanged) := by
  exact ⟨fun _ _ held => held, fun _ _ _ => trivial⟩

theorem withEffects_code
    (effects : Nat → Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop)
    (unchanged : ∀ i t s, effects i t s t s) {i r : Nat} {t s : Sparse.State} {e : Source.Expr}
    (code : Code e) :
    SlotRelated (withEffects (target := target) (source := source) effects unchanged i) r (asThread e) (asThread e) t s :=
  .inl ⟨e, e, rfl, rfl, .same code⟩

theorem withEffects_effect
    (effects : Nat → Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop)
    (unchanged : ∀ i t s, effects i t s t s) {i : Nat} {t s t' s' : Sparse.State} :
    (withEffects (target := target) (source := source) effects unchanged i).effect t s t' s' ↔ effects i t s t' s' :=
  Iff.rfl

/-- Keep the original finite component prefix. Every appended position
can host a closed memory-free parent continuation or child. -/
def extend (slots : Nat → Component target source Eq) (count i : Nat) : Component target source Eq :=
  if i < count then slots i else component

theorem extend_old (slots : Nat → Component target source Eq) {count i : Nat}
    (old : i < count) : extend slots count i = slots i := by simp [extend, old]

private theorem extend_fresh (slots : Nat → Component target source Eq) {count i : Nat}
    (fresh : ¬ i < count) : extend slots count i = component := by simp [extend, fresh]

theorem new_slot (slots : Nat → Component target source Eq) {count i r : Nat}
    {e : Source.Expr} {t s : Sparse.State} (fresh : count ≤ i) (code : Code e) :
    SlotRelated (extend slots count i) r (asThread e) (asThread e) t s := by
  rw [extend_fresh slots (Nat.not_lt.mpr fresh)]
  exact .inl ⟨e, e, rfl, rfl, .same code⟩

theorem delayed_slot (slots : Nat → Component target source Eq) {count i r : Nat}
    {v : Source.Result} {e : Source.Expr} {t s : Sparse.State}
    (fresh : count ≤ i) (done : Returns v e) :
    SlotRelated (extend slots count i) r (asThread v.toExpr) (asThread e) t s := by
  rw [extend_fresh slots (Nat.not_lt.mpr fresh)]
  exact .inl ⟨v.toExpr, e, rfl, rfl, .delayed done⟩

theorem compatible {slots : Nat → Component target source Eq} (compat : Compatible slots) (count : Nat) :
    Compatible (extend slots count) := by
  constructor
  · intro i j r a b t s t' s' apart effect held
    by_cases oldI : i < count
    · by_cases oldJ : j < count
      · rw [extend_old slots oldI] at effect
        rw [extend_old slots oldJ] at held ⊢
        exact compat.related apart effect held
      · rw [extend_fresh slots oldJ] at held ⊢
        exact held
    · rw [extend_fresh slots oldI] at effect
      change t' = t ∧ s' = s at effect
      obtain ⟨rfl, rfl⟩ := effect
      exact held
  · intro i j t s t' s' apart effect held
    by_cases oldI : i < count
    · by_cases oldJ : j < count
      · rw [extend_old slots oldI] at effect
        rw [extend_old slots oldJ] at held ⊢
        exact compat.world apart effect held
      · rw [extend_fresh slots oldJ]
        exact trivial
    · rw [extend_fresh slots oldI] at effect
      change t' = t ∧ s' = s at effect
      obtain ⟨rfl, rfl⟩ := effect
      exact held

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Administrative
