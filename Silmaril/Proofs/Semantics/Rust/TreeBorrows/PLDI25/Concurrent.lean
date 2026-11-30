module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

variable {Expr Value State : Type}
variable {step targetStep sourceStep : Step Expr Value State}
variable {observe : Value → Value → Prop}

private theorem lookup_bound {α : Type} {xs : List α} {i : Nat} {x : α}
    (lookup : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp lookup).choose

theorem local_to_pool {n i : Nat} {first last : Thread Expr Value} {state : State}
    {pool : Pool Expr Value State} (lookup : pool.threads[i]? = some first)
    (run : LocalSteps step n first pool.state last state) :
    PoolSteps step pool (List.replicate n i) (pool.replace i last state) := by
  generalize initial : pool.state = s at run
  induction run generalizing pool with
  | refl =>
    rcases pool with ⟨threads, state⟩
    cases initial
    obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp lookup
    simpa [Pool.replace, ← atIndex, List.set_getElem_self bound] using
      (PoolSteps.refl : PoolSteps step ⟨threads, state⟩ [] ⟨threads, state⟩)
  | @cons e next last s nextState finalState n head tail ih =>
    cases initial
    have nextLookup : (pool.replace i next nextState).threads[i]? = some next :=
      List.getElem?_set_self (lookup_bound lookup)
    have runTail := ih nextLookup rfl
    rw [List.replicate_succ]
    exact .cons (.run lookup head) (by simpa [Pool.replace, List.set_set] using runTail)

private theorem steps_append {a b c : Pool Expr Value State} {is js : List Nat}
    (first : PoolSteps step a is b) (last : PoolSteps step b js c) :
    PoolSteps step a (is ++ js) c := by
  induction first with
  | refl => exact last
  | cons head _ ih => exact .cons head (ih last)

private theorem safe_after {a b : Pool Expr Value State} {is : List Nat}
    (run : PoolSteps step a is b) (safe : PoolSafe step a) : PoolSafe step b := by
  intro _ _ later _ _ lookup
  exact safe (steps_append run later) lookup

private theorem peer_exists {target source : Pool Expr Value State} {i : Nat}
    {t : Thread Expr Value} (len : target.threads.length = source.threads.length)
    (lookup : target.threads[i]? = some t) :
    ∃ s, source.threads[i]? = some s := by
  have bound := lookup_bound lookup
  rw [len] at bound
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩⟩

private theorem related_replace (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} {i : Nat} {t s t' s' : Thread Expr Value}
    {stateT stateS : State} (related : sim.Related target source)
    (lookupT : target.threads[i]? = some t) (lookupS : source.threads[i]? = some s)
    (state : sim.stateRel stateT stateS (source.threads.set i s'))
    (slot : sim.threadRel i t' s') :
    sim.Related (target.replace i t' stateT) (source.replace i s' stateS) := by
  refine ⟨state, by simpa [Pool.replace] using related.2.1, ?_⟩
  intro j a b atT atS
  by_cases same : i = j
  · subst j
    have eqT : t' = a := Option.some.inj
      ((List.getElem?_set_self (lookup_bound lookupT)).symm.trans atT)
    have eqS : s' = b := Option.some.inj
      ((List.getElem?_set_self (lookup_bound lookupS)).symm.trans atS)
    simpa [eqT, eqS] using slot
  · exact related.2.2 j a b (by simpa [Pool.replace, same] using atT)
      (by simpa [Pool.replace, same] using atS)

private theorem match_step (sim : LocalSimulation targetStep sourceStep observe)
    {target source next : Pool Expr Value State} {i : Nat}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (run : PoolStep targetStep target i next) :
    ∃ n last, PoolSteps sourceStep source (List.replicate n i) last ∧ sim.Related next last := by
  cases run with
  | run lookupT head =>
    obtain ⟨peer, lookupS⟩ := peer_exists related.2.1 lookupT
    obtain ⟨n, peer', state', steps, stateRel, threadRel, _⟩ :=
      sim.matchStep related.1 lookupS safe (related.2.2 _ _ _ lookupT lookupS) head
    exact ⟨n, _, local_to_pool lookupS steps,
      related_replace sim related lookupT lookupS stateRel threadRel⟩

theorem match_pool_steps (sim : LocalSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {schedule : List Nat}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target schedule last) :
    ∃ schedule' last', PoolSteps sourceStep source schedule' last' ∧ sim.Related last last' := by
  induction run generalizing source with
  | refl => exact ⟨[], source, .refl, related⟩
  | cons head _ ih =>
    obtain ⟨_, middle, prefixRun, related'⟩ := match_step sim related safe head
    obtain ⟨_, last', suffixRun, related''⟩ := ih related' (safe_after prefixRun safe)
    exact ⟨_, last', steps_append prefixRun suffixRun, related''⟩

theorem target_safe (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source) :
    PoolSafe targetStep target := by
  intro _ _ run _ _ lookupT
  obtain ⟨_, _, runS, related'⟩ := match_pool_steps sim related safe run
  obtain ⟨_, lookupS⟩ := peer_exists related'.2.1 lookupT
  exact sim.progress related'.1 lookupS (safe_after runS safe)
    (related'.2.2 _ _ _ lookupT lookupS)

theorem match_return (sim : LocalSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {schedule : List Nat} {i : Nat}
    {value : Value} (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target schedule last) (result : last.threads[i]? = some (.inr value)) :
    ∃ schedule' last' value', PoolSteps sourceStep source schedule' last' ∧
      last'.threads[i]? = some (.inr value') ∧ observe value value' := by
  obtain ⟨_, _, runS, related'⟩ := match_pool_steps sim related safe run
  obtain ⟨_, lookupS⟩ := peer_exists related'.2.1 result
  obtain ⟨_, _, _, suffix, obs⟩ := sim.finish related'.1 lookupS (safe_after runS safe)
    (related'.2.2 _ _ _ result lookupS)
  exact ⟨_, _, _, steps_append runS (local_to_pool lookupS suffix),
    List.getElem?_set_self (lookup_bound lookupS), obs⟩

theorem target_safe_and_match_returns_or_source_ub (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} (related : sim.Related target source) :
    ReachableUB sourceStep source ∨
      (PoolSafe targetStep target ∧
        ∀ {schedule : List Nat} {last : Pool Expr Value State} {value : Value},
        PoolSteps targetStep target schedule last → last.threads[0]? = some (.inr value) →
        ∃ schedule' last' value', PoolSteps sourceStep source schedule' last' ∧
          last'.threads[0]? = some (.inr value') ∧ observe value value') := by
  classical
  by_cases ub : ReachableUB sourceStep source
  · exact .inl ub
  · have safe : PoolSafe sourceStep source := by
      intro schedule last run i e lookup
      exact Classical.byContradiction fun stuck => ub ⟨schedule, last, run, i, e, lookup, stuck⟩
    exact .inr ⟨target_safe sim related safe, fun run result => match_return sim related safe run result⟩

-- Each delay is one outer `Let BAnon (Val [])`, with a singleton integer result
-- at the end. `expr_semantics.v:LetPS, subst'` peel one delay without changing shared state.
private abbrev LetPool := Pool (Nat × Int) Int Unit

private def delayed (n : Nat) (value : Int) : Thread (Nat × Int) Int :=
  match n with
  | 0 => .inr value
  | n + 1 => .inl (n, value)

private inductive LetStep : Step (Nat × Int) Int Unit
  | letAnon (n : Nat) (value : Int) : LetStep () (n, value) (delayed n value) ()

private def returnValue (thread : Thread (Nat × Int) Int) : Int :=
  match thread with
  | .inl (_, value) | .inr value => value

private def delayCount (thread : Thread (Nat × Int) Int) : Nat :=
  match thread with
  | .inl (n, _) => n + 1
  | .inr _ => 0

private theorem delayed_return (n : Nat) (value : Int) :
    LocalSteps LetStep n (delayed n value) () (.inr value) () := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .cons (.letAnon n value) ih

private def letSimulation : LocalSimulation LetStep LetStep Eq where
  stateRel := fun _ _ _ => True
  threadRel := fun _ t s => returnValue t = returnValue s
  rank := fun _ t _ => delayCount t
  progress := by
    intro state _ _ e _ _ _ _ _
    obtain ⟨n, value⟩ := e
    cases state
    exact ⟨_, (), .letAnon n value⟩
  matchStep := by
    intro _ _ _ _ _ peer _ _ _ _ related head
    cases head with
    | letAnon n value =>
      refine ⟨0, peer, _, .refl, trivial, ?_, ?_⟩
      · cases n <;> exact related
      · intro _
        cases n <;> exact Nat.lt_succ_self _
  finish := by
    intro _ source _ _ peer _ _ _ related
    cases source.state
    cases peer with
    | inl e =>
      obtain ⟨n, value⟩ := e
      exact ⟨n + 1, value, (), delayed_return (n + 1) value, related⟩
    | inr value => exact ⟨0, value, (), .refl, related⟩

-- The target interleaves two threads. Each step match stutters on the
-- source side, which finishes its own three-step main thread after the match.
private theorem anonymous_let_interleaving :
    ∃ schedule last, PoolSteps LetStep ⟨[delayed 3 10, delayed 0 20], ()⟩ schedule last ∧
      last.threads[0]? = some (.inr 10) := by
  let target : LetPool := ⟨[delayed 2 10, delayed 1 20], ()⟩
  let source : LetPool := ⟨[delayed 3 10, delayed 0 20], ()⟩
  have related : letSimulation.Related target source := by
    refine ⟨trivial, rfl, ?_⟩
    intro i t s lookupT lookupS
    cases i with
    | zero => cases lookupT; cases lookupS; rfl
    | succ i =>
      cases i with
      | zero => cases lookupT; cases lookupS; rfl
      | succ i => simp [target] at lookupT
  have safe : PoolSafe LetStep source := by
    intro _ last _ _ e _
    cases last.state
    exact ⟨_, (), .letAnon e.1 e.2⟩
  let last : LetPool := ⟨[delayed 0 10, delayed 0 20], ()⟩
  have run : PoolSteps LetStep target [0, 1, 0] last :=
    .cons (.run rfl (.letAnon 1 10))
      (.cons (.run rfl (.letAnon 0 20)) (.cons (.run rfl (.letAnon 0 10)) .refl))
  obtain ⟨schedule, final, value, runS, lookup, eq⟩ := match_return letSimulation related safe run
    (show last.threads[0]? = some (.inr 10) from rfl)
  exact ⟨schedule, final, runS, eq ▸ lookup⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Concurrent
