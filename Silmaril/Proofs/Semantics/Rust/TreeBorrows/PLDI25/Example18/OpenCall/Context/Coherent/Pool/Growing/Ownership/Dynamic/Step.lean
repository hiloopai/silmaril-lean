module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel overwrite seq callExpr)
open Example18.OpenCall.Context (allocation_step)
open Example18.OpenCall.Context.Coherent (call_edge)
open Example18.OpenCall.Context.Coherent.Pool.Growing (discard_selected discard_inv)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic
open Example18.OpenCall.Context.Whole.EmptyMain (local_replay)
open Example18.Entry.Interleaved.FinitePools.Fork

variable {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {assigned : Assignment}
variable {plans : List Plan} {t s t' : Example18.Pool} {i : Nat} {target source : Program}

theorem thread_at (held : WithPlans rel view owners assigned plans t s) {plan : Plan}
    (found : plans[i]? = some plan) :
    t.threads[i]? = some (plan.thread true) ∧ s.threads[i]? = some (plan.thread false) := by
  simp [held.targetCode, held.sourceCode, List.getElem?_map, found]

theorem lookup_plan (held : WithPlans rel view owners assigned plans t s) {a : Thread}
    (lookup : t.threads[i]? = some a) : ∃ plan, plans[i]? = some plan ∧ plan.thread true = a := by
  rw [held.targetCode, List.getElem?_map] at lookup
  cases found : plans[i]? with
  | none => simp [found] at lookup
  | some p => exact ⟨p, rfl, Option.some.inj (by simpa only [found, Option.map_some] using lookup)⟩

private theorem fits_effect {j : Nat} {plan : Plan} {u v u' v' : Sparse.State}
    (held : Fits view assigned j v plan) (effect : Effect view assigned i u v u' v') :
    Fits view assigned j v' plan := by
  refine ⟨held.separated, ?_⟩
  intro ⟨block, tag⟩ member
  obtain ⟨old, byte⟩ := held.roots (block, tag) member
  cases effect with
  | pure => exact ⟨old, byte⟩
  | @write written writer oldValue value owned =>
    by_cases atByte : block = written
    · subst block
      exact ⟨value, written_byte byte value⟩
    · exact ⟨old, { byte with byte := by simpa [overwrite, atByte] using byte.byte }⟩

private theorem replace_pair (held : WithPlans rel view owners assigned plans t s)
    {plan tail : Plan} {back : Sparse.State} (found : plans[i]? = some plan)
    (effect : Effect view assigned i t.state s.state t.state back)
    (next : Fits view assigned i back tail) :
    WithPlans rel view owners assigned (plans.set i tail)
      (t.replace i (tail.thread true) t.state) (s.replace i (tail.thread false) back) := by
  refine ⟨state_after_effect effect held.related, wf_after_effect effect held.wf, ?_, ?_, ?_, ?_⟩
  · simp [Concurrent.Pool.replace, held.targetCode]
  · simp [Concurrent.Pool.replace, held.sourceCode]
  · simpa [AssignedWithin, Concurrent.Pool.replace] using held.inside
  · intro j plan lookup
    by_cases same : j = i
    · subst j
      rw [List.getElem?_set_self ((List.getElem?_eq_some_iff.mp found).1)] at lookup
      cases lookup
      exact next
    · rw [List.getElem?_set_ne (Ne.symm same)] at lookup
      have sibling := held.fits lookup
      refine ⟨sibling.separated, ?_⟩
      intro root mem
      obtain ⟨old, owned⟩ := sibling.roots root mem
      exact ⟨old, effect_foreign_byte effect same owned⟩

private theorem retain_parent {parent child : Plan} {fresh : Nat}
    (held : Fits view assigned i s.state (.fork parent child)) :
    Fits view (split assigned i fresh child.transfer) i s.state (.discard (.val [.poison]) parent) := by
  refine ⟨held.separated.1, ?_⟩
  intro root mem
  obtain ⟨old, byte⟩ := held.roots root (List.mem_append_left _ mem)
  have kept := held.separated.2.2 root mem
  exact ⟨old, by simpa only [kept, Bool.false_eq_true, ↓reduceIte] using
    (split_byte (fresh := fresh) (child := child.transfer) byte)⟩

private theorem move_child {parent child : Plan} {fresh : Nat}
    (held : Fits view assigned i s.state (.fork parent child)) :
    Fits view (split assigned i fresh child.transfer) fresh s.state child := by
  refine ⟨held.separated.2.1, ?_⟩
  intro root mem
  obtain ⟨old, byte⟩ := held.roots root (List.mem_append_right _ mem)
  have moved : child.transfer root.1 = true :=
    List.any_eq_true.mpr ⟨root, mem, by simp⟩
  exact ⟨old, by simpa only [moved, ↓reduceIte] using
    (split_byte (fresh := fresh) (child := child.transfer) byte)⟩

private theorem split_frame {parent fresh j : Nat} {child : Plan} {plan : Plan}
    (apart : j ≠ parent) (held : Fits view assigned j s.state plan) :
    Fits view (split assigned parent fresh child.transfer) j s.state plan := by
  refine ⟨held.separated, ?_⟩
  intro root mem
  obtain ⟨old, byte⟩ := held.roots root mem
  exact ⟨old, split_sibling apart byte⟩

theorem fork_step (held : WithPlans rel view owners assigned plans t s) {parent child : Plan}
    {spawned : List Source.Expr} (found : plans[i]? = some (.fork parent child))
    (actual : Step target t i spawned t') :
    let fresh := t.threads.length
    let tail := Plan.discard (.val [.poison]) parent
    let back := replaceAndAppend s i (tail.thread false) s.state [child.code false]
    spawned = [child.code true] ∧ Step source s i [child.code false] back ∧
      WithPlans rel view owners (split assigned i fresh child.transfer)
        (plans.set i tail ++ [child]) t' back := by
  have ⟨atT, atS⟩ := thread_at held found
  obtain ⟨rfl, rfl⟩ := fork_selected_inv atT actual
  intro fresh tail back
  have birth : Step source s i [child.code false] back := fork_selected atS
  have lengths : t.threads.length = s.threads.length := by simp [held.targetCode, held.sourceCode]
  have ⟨_, _, _, inside⟩ := split_at_fork held.inside child.transfer atS birth
  rw [← lengths] at inside
  refine ⟨rfl, birth, ⟨held.related, held.wf, ?_, ?_, inside, ?_⟩⟩
  · simp [tail, replaceAndAppend, Concurrent.Pool.replace, held.targetCode, Plan.thread, Plan.code]
    rfl
  · simp [back, replaceAndAppend, Concurrent.Pool.replace, held.sourceCode, Plan.thread]
  · intro j plan lookup
    have size : fresh = plans.length := by simp [fresh, held.targetCode]
    have own := held.fits found
    by_cases old : j < plans.length
    · rw [List.getElem?_append_left (by simpa using old)] at lookup
      by_cases selected : j = i
      · subst j
        rw [List.getElem?_set_self ((List.getElem?_eq_some_iff.mp found).1)] at lookup
        cases lookup
        exact retain_parent own
      · rw [List.getElem?_set_ne (Ne.symm selected)] at lookup
        exact split_frame selected (held.fits lookup)
    · have bound := (List.getElem?_eq_some_iff.mp lookup).1
      simp only [List.length_append, List.length_set, List.length_singleton] at bound
      have eq : j = plans.length := by omega
      subst j
      have same : (plans.set i tail ++ [child])[plans.length]? = some child := by simp
      cases Option.some.inj (lookup.symm.trans same)
      rw [← size]
      exact move_child own

theorem store_step (held : WithPlans rel view owners assigned plans t s) {tail : Plan}
    {block : Block} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    {spawned : List Source.Expr} (found : plans[i]? = some (.store block tag value tail))
    (actual : Step target t i spawned t') :
    let heap := overwrite s.state (block, 0) value
    let back := s.replace i (tail.thread false) heap
    spawned = [] ∧ Concurrent.PoolSteps (Entry.Scheduled.Step source) s [i, i] back ∧
      WithPlans rel view owners assigned (plans.set i tail) t' back ∧
      LocalByte view assigned i block tag value back.state ∧
      SiblingFrame assigned i s.state back.state := by
  have ⟨atT, atS⟩ := thread_at held found
  obtain ⟨rfl, rfl⟩ := discard_inv (result := .val [.poison]) (tail := tail.code true) atT actual
  have fit := held.fits found
  obtain ⟨_, cell⟩ := fit.roots (block, tag) (by simp [Plan.roots])
  obtain ⟨trace, restored⟩ := replay_owned_write (program := source) (tail := tail.code false)
    held.related held.wf cell value
  have next : Fits view assigned i s.state tail :=
    ⟨fit.separated, fun root mem => fit.roots root (List.mem_cons_of_mem _ mem)⟩
  exact ⟨rfl, (local_replay trace).toPool atS,
    replace_pair held found restored.effect (fits_effect next restored.effect),
    restored.selected, restored.siblings⟩

private theorem discard_step (held : WithPlans rel view owners assigned plans t s)
    {value : Source.Result} {tail : Plan} {spawned : List Source.Expr}
    (found : plans[i]? = some (.discard value tail)) (actual : Step target t i spawned t') :
    spawned = [] ∧ ∃ s', Finite.Steps source s [i] s' ∧ Related rel view owners assigned t' s' := by
  have ⟨atT, atS⟩ := thread_at held found
  obtain ⟨rfl, rfl⟩ := discard_inv (result := value) (tail := tail.code true) atT actual
  have fit := held.fits found
  exact ⟨rfl, _, .cons (discard_selected (result := value) (tail := tail.code false) atS) .refl,
    _, replace_pair held found .pure ⟨fit.separated, fit.roots⟩⟩

private theorem spin_edge {program : Program} (table : SpinTable program) (state : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head program) spinCode state spinCode state [] := by
  have edge := call_edge table (.val []) state
  change Source.PrimStep (Entry.Allocation.Head program) spinCode state
    ((OpenCall.Function.mk "unused" spinCode).apply (.val [])) state [] at edge
  have same : (OpenCall.Function.mk "unused" spinCode).apply (.val []) = spinCode := by
    simp [spinCode, callExpr, OpenCall.Function.apply, Result.toExpr,
      Expr.subst.eq_2, Expr.subst.eq_13, Expr.subst.eq_17]
  rwa [same] at edge

private theorem replace_live_self {p : Example18.Pool} {i : Nat} {e : Source.Expr}
    (found : p.threads[i]? = some (.inl e)) : p.replace i (.inl e) p.state = p := by
  obtain ⟨inRange, atI⟩ := List.getElem?_eq_some_iff.mp found
  cases p
  simp only [Concurrent.Pool.replace, Concurrent.Pool.mk.injEq, and_true]
  exact atI ▸ List.set_getElem_self inRange

theorem spin_selected {program : Program} (table : SpinTable program) {p : Example18.Pool} {i : Nat}
    (found : p.threads[i]? = some (.inl spinCode)) : Step program p i [] p := by
  have edge : Entry.Scheduled.Step program p.state spinCode (.inl spinCode) p.state :=
    ⟨_, allocation_step (spin_edge table p.state), rfl⟩
  have actual := empty_step_iff.mpr (.run found edge)
  rwa [replace_live_self found] at actual

private theorem spin_inv {program : Program} (table : SpinTable program)
    {p p' : Example18.Pool} {i : Nat} {spawned : List Source.Expr}
    (found : p.threads[i]? = some (.inl spinCode)) (actual : Step program p i spawned p') :
    spawned = [] ∧ p' = p := by
  have edge := spin_edge table p.state
  have nil := Finite.empty_of_ready found ⟨.inl spinCode, p.state, spinCode, allocation_step edge, rfl⟩ actual
  subst spawned
  cases empty_step_iff.mp actual with
  | @run input next state lookup chosen =>
    cases Option.some.inj (lookup.symm.trans found)
    obtain ⟨out, moved, rfl⟩ := chosen
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Entry.Scheduled.primitive_unique edge moved)
    exact ⟨rfl, replace_live_self found⟩

theorem selected (tableT : SpinTable target) (tableS : SpinTable source)
    (held : Related rel view owners assigned t s) {spawned : List Source.Expr}
    (actual : Step target t i spawned t') :
    ∃ n next s', n ≠ 0 ∧ Finite.Steps source s (List.replicate n i) s' ∧
      Related rel view owners next t' s' ∧ AssignmentStep assigned i t.threads.length spawned next := by
  obtain ⟨plans, held⟩ := held
  obtain ⟨_, lookup⟩ := Finite.selected_lookup actual
  obtain ⟨plan, atPlan, expr⟩ := lookup_plan held lookup
  cases plan with
  | result v => cases v <;> cases expr
  | spin =>
    have ⟨atT, atS⟩ := thread_at held atPlan
    obtain ⟨rfl, rfl⟩ := spin_inv tableT atT actual
    exact ⟨1, assigned, s, nofun, .cons (spin_selected tableS atS) .refl, ⟨_, held⟩, .same⟩
  | discard v tail =>
    obtain ⟨rfl, back, run, next⟩ := discard_step held atPlan actual
    exact ⟨1, assigned, back, nofun, run, next, .same⟩
  | store block tag value tail =>
    obtain ⟨rfl, run, next, _, _⟩ := store_step (source := source) held atPlan actual
    exact ⟨2, assigned, _, nofun, Finite.of_scheduled run, ⟨_, next⟩, .same⟩
  | fork parent child =>
    obtain ⟨rfl, birth, next⟩ := fork_step (source := source) held atPlan actual
    exact ⟨1, _, _, nofun, .cons birth .refl, ⟨_, next⟩, .birth child⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic
