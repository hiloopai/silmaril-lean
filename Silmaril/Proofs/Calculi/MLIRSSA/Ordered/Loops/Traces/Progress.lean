module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Machine

/-! Completeness of the silent search. In a loop, leastness rules out
infinitely many silent restarts before an observable head. -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open _root_.SSA (Tree)

section Trees

variable {E X Y : Type} {R : E → Type}

/-- Before the first request, the computation either asks for input
or immediately returns a value satisfying the postcondition. -/
private def Before (t : Tree R X) (P : X → Prop) : Prop :=
  t ≠ ⊥ ∧ ∀ x, t = Tree.ret x → P x

private theorem before_ret {P : X → Prop} {x : X} (h : P x) : Before (Tree.ret (R := R) x) P :=
  ⟨(Tree.bot_ne_ret x).symm, fun _ eq => Tree.ret_inj eq ▸ h⟩

private theorem before_bind {t : Tree R X} {k : X → Tree R Y} {P : Y → Prop} {Q : X → Prop}
    (h : Before (Tree.bind t k) P) (next : ∀ x, Before (k x) P → Q x) : Before t Q := by
  refine ⟨fun e => h.1 (by rw [e, Tree.bot_bind]), ?_⟩
  intro x e
  rw [e, Tree.ret_bind] at h
  exact next x h

private theorem before_loop {f : X → Tree R (Y ⊕ X)} {P : Y → Prop} {Q : X → Prop} {x : X}
    (h : Before (Tree.dagger f x) P) (step : ∀ p, Before (f p) (Sum.elim P Q) → Q p) : Q x := by
  obtain ⟨z, path, stop, eq⟩ := Tree.dagger_ne_bot h.1
  rw [eq, Tree.dagger_fix] at h
  have hz : Q z := by
    apply step
    refine ⟨fun e => h.1 (by rw [e, Tree.bot_bind]), ?_⟩
    rintro (y | p) e
    · exact h.2 y (by rw [e, Tree.ret_bind]; rfl)
    · exact (stop p e).elim
  clear eq stop h
  induction path with
  | refl => exact hz
  | step e _ ih =>
    apply step
    rw [e]
    exact before_ret (ih hz)

end Trees

variable {V : Type} {D : Dialect.{0,0} V PUnit} {M : Model D}
  {g : Scope V} {a b c : Row V}

private def Ready (q : Config M b) : Prop := ∃ h, First q h

private theorem ready_step {q q' : Config M b} (h : advance q = .inr q') (next : Ready q') :
    Ready q :=
  next.imp fun _ first => .step h.symm first

private def Accept (k : Stack M b a) (r : Result M a) := Ready (.answer r k)

private def Responsive (code : Code D g a) (k : Stack M b a) : Prop :=
  ∀ env s, Before (source M code env s) (Accept k) → Ready (.eval code env s k)

private theorem ready_rest (env : Env M g) (next : Code D (g ++ [a]) c) (k : Stack M b c)
    (ih : Responsive next k) (r : Result M a)
    (h : Before (resume M (fun p => source M next (env.snoc p.1) p.2) r) (Accept k)) :
    Accept (.rest env next k) r := by
  cases r with
  | inl e => exact ready_step rfl (h.2 (.inl e) rfl)
  | inr p => exact ready_step rfl (ih _ _ h)

private theorem ready_enter (body : Code D [a] (.control 2 :: a)) (k : Stack M b a)
    (ih : Responsive body (.loop body k)) (p : Carry M a)
    (h : Before (Tree.dagger (round M (source M body)) p) (Accept k)) :
    Ready (enter body k p) := by
  refine before_loop (Q := fun p => Ready (enter body k p)) h fun x hx => ih _ _ ?_
  refine before_bind hx fun r hr => ?_
  have ht := hr.2 (turn M r) rfl
  unfold Accept
  refine ready_step rfl ?_
  cases e : turn M r <;> rw [e] at ht <;> exact ht

private theorem responsive (code : Code D g a) (k : Stack M b a) : Responsive code k := by
  induction code with
  | «yield» w =>
    intro env s h
    exact ready_step rfl (h.2 _ rfl)
  | prim f w next ih =>
    intro env s _
    exact ⟨_, .done rfl⟩
  | choose w arms next ha hn =>
    intro env s h
    erw [source] at h
    cases e : w.read .nil env with
    | cons i xs =>
      erw [e] at h
      apply ready_step (q' := .eval (arms i.down) (xs, .unit) s (.rest env next k)) (by erw [advance, e]; rfl)
      exact ha i.down _ _ _ (before_bind h (ready_rest env next k (hn k)))
  | feedback w body next hb hn =>
    intro env s h
    refine ready_step rfl (ready_enter body _ (hb _) _ ?_)
    exact before_bind h (ready_rest env next k (hn k))

private theorem before_stack {t : Behavior M a} {k : Stack M b a}
    (h : Tree.bind t k.apply ≠ ⊥) (ih : ∀ r, k.apply r ≠ ⊥ → Accept k r) :
    Before t (Accept k) :=
  before_bind (P := fun _ => True) ⟨h, fun _ _ => trivial⟩ fun r hr => ih r hr.1

private theorem ready_stack (k : Stack M b a) (r : Result M a) (h : k.apply r ≠ ⊥) : Accept k r := by
  induction k with
  | done => exact ⟨.done r, .done rfl⟩
  | rest env next k ih =>
    exact ready_rest env next k (responsive next k) r (before_stack h ih)
  | loop body k ih =>
    rw [Stack.apply] at h
    have ht := before_stack h ih
    unfold Accept
    refine ready_step rfl ?_
    cases e : turn M r <;> rw [e] at ht
    · exact ht.2 _ rfl
    · exact ready_enter body k (responsive body _) _ ht

theorem first_complete {q : Config M b} (h : denote q ≠ ⊥) : ∃ head, First q head := by
  cases q with
  | eval code env s k => exact responsive code k env s (before_stack h (ready_stack k))
  | answer r k => exact ready_stack k r h

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
