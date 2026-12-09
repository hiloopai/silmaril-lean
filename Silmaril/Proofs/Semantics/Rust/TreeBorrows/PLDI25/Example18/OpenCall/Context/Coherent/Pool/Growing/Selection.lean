module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ResultRel seq)
open Example18.OpenCall.Context (allocation_step)
open Example18.OpenCall.Context.Coherent
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible SlotRelated)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.OpenCall.Context.Whole.EmptyMain (local_replay)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Concurrent (PoolStep)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

theorem bound {p : Example18.Pool} {i : Nat} {a : Thread} (lookup : p.threads[i]? = some a) :
    i < p.threads.length :=
  (List.getElem?_eq_some_iff.mp lookup).1

theorem source_at {r : Nat → Nat} {t s : Example18.Pool} {i : Nat} {a : Thread}
    (held : Related slots r t s) (found : t.threads[i]? = some a) : ∃ b, s.threads[i]? = some b := by
  have inRange := held.1 ▸ bound found
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨inRange, rfl⟩⟩

theorem is_running {a e : Source.Expr} (eq : (.inl e : Thread) = asThread a) :
    a = e ∧ a.toResult = none := by
  cases status : a.toResult <;> simp_all [asThread]

theorem is_return {a : Source.Expr} {v : Source.Result} (eq : (.inr v : Thread) = asThread a) :
    a.toResult = some v := by
  cases status : a.toResult <;> simp_all [asThread]

private theorem slot_frame (compat : Compatible slots) {i j r : Nat} {t s t' s' : Sparse.State}
    {a b : Thread} (apart : i ≠ j) (effect : (slots i).effect t s t' s')
    (held : SlotRelated (slots j) r a b t s) :
    SlotRelated (slots j) r a b t' s' := by
  rcases held with ⟨e, f, rfl, rfl, rel⟩ | ⟨v, w, rfl, rfl, zero, world, seen⟩
  · exact .inl ⟨e, f, rfl, rfl, compat.related apart effect rel⟩
  · exact .inr ⟨v, w, rfl, rfl, zero, compat.world apart effect world, seen⟩

theorem frame_at (compat : Compatible slots) {i j n r : Nat} {t s t' s' : Sparse.State}
    {a b : Thread} (selected : i < n) (apart : i ≠ j) (effect : (slots i).effect t s t' s')
    (held : At slots n j r t s a b) : At slots n j r t' s' a b := by
  induction held with
  | ordinary held => exact .ordinary (slot_frame compat apart effect held)
  | discard v w _ next => exact .discard v w (next apart effect)
  | pending ranks _ _ parent children =>
    exact .pending ranks (parent apart effect) fun k future =>
      children k future (Nat.ne_of_lt (Nat.lt_of_lt_of_le selected future)) effect
  | replayFork replay ranks parent children _ _ =>
    let transported : ForkReplay slots _ _ _ t' s' :=
      ⟨replay.after, fun later => replay.run (.step apart effect later)⟩
    exact .replayFork transported ranks (fun later => parent (.step apart effect later))
      (fun later k fresh => children (.step apart effect later) k fresh)

theorem enlarge_at {n n' i r : Nat} {t s : Sparse.State} {a b : Thread}
    (size : n ≤ n') (held : At slots n i r t s a b) : At slots n' i r t s a b := by
  induction held with
  | ordinary rel => exact .ordinary rel
  | discard v w _ next => exact .discard v w next
  | pending ranks _ _ parent children =>
    exact .pending ranks parent fun j fresh => children j (Nat.le_trans size fresh)
  | replayFork replay ranks _ _ parent children =>
    exact .replayFork replay ranks parent fun later j fresh => children later j (Nat.le_trans size fresh)

private def setRank (r : Nat → Nat) (i rank : Nat) (j : Nat) := if j = i then rank else r j

private theorem replace
    {r : Nat → Nat} {t s : Example18.Pool} {i rank : Nat} {a b a' b' : Thread} {t' s' : Sparse.State}
    (held : Related slots r t s) (atT : t.threads[i]? = some a) (atS : s.threads[i]? = some b)
    (next : At slots t.threads.length i rank t' s' a' b')
    (keep : ∀ {j k : Nat} {x y : Thread}, i ≠ j →
      At slots t.threads.length j k t.state s.state x y → At slots t.threads.length j k t' s' x y) :
    Related slots (setRank r i rank) (t.replace i a' t') (s.replace i b' s') := by
  refine ⟨by simpa [Concurrent.Pool.replace] using held.1, ?_⟩
  intro j x y tx sy
  change (t.threads.set i a')[j]? = some x at tx
  change (s.threads.set i b')[j]? = some y at sy
  by_cases same : j = i
  · subst j
    rw [List.getElem?_set_self (bound atT)] at tx
    rw [List.getElem?_set_self (bound atS)] at sy
    cases tx
    cases sy
    simpa [Concurrent.Pool.replace, setRank] using next
  · rw [List.getElem?_set_ne (Ne.symm same)] at tx sy
    simpa [Concurrent.Pool.replace, setRank, same] using
      keep (Ne.symm same) (held.2 j x y tx sy)

private theorem append_length (p : Example18.Pool) (i : Nat) (parent : Thread) (child : Source.Expr) :
    (replaceAndAppend p i parent p.state [child]).threads.length = p.threads.length + 1 := by
  simp [replaceAndAppend, Concurrent.Pool.replace]

private theorem append_old {p : Example18.Pool} {i j : Nat} {parent : Thread} {child : Source.Expr}
    (old : j < p.threads.length) :
    (replaceAndAppend p i parent p.state [child]).threads[j]? = (p.threads.set i parent)[j]? := by
  simp [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left, old]

private theorem append_child (p : Example18.Pool) (i : Nat) (parent : Thread) (child : Source.Expr) :
    (replaceAndAppend p i parent p.state [child]).threads[p.threads.length]? = some (asThread child) := by
  simp [replaceAndAppend, Concurrent.Pool.replace]

private theorem register_framed_child {r : Nat → Nat} {t s : Example18.Pool} {i rChild : Nat}
    {a b parentT parentS : Thread} {ct cs : Source.Expr}
    (aligned : t.threads.length = s.threads.length)
    (atT : t.threads[i]? = some a) (atS : s.threads[i]? = some b)
    (others : ∀ {j x y}, j ≠ i → t.threads[j]? = some x → s.threads[j]? = some y →
      At slots t.threads.length j (r j) t.state s.state x y)
    (parent : At slots t.threads.length i (r i) t.state s.state parentT parentS)
    (child : At slots t.threads.length t.threads.length rChild t.state s.state (asThread ct) (asThread cs)) :
    Related slots (register r t.threads.length rChild)
      (replaceAndAppend t i parentT t.state [ct]) (replaceAndAppend s i parentS s.state [cs]) := by
  refine ⟨by rw [append_length, append_length, aligned], ?_⟩
  intro j x y tx sy
  have limit := bound tx
  rw [append_length] at limit
  by_cases old : j < t.threads.length
  · have oldS := aligned ▸ old
    rw [append_old old] at tx
    rw [append_old oldS] at sy
    have unchanged : register r t.threads.length rChild j = r j := by
      simp [register, Nat.ne_of_lt old]
    rw [unchanged, append_length]
    by_cases selected : j = i
    · subst j
      rw [List.getElem?_set_self (bound atT)] at tx
      rw [List.getElem?_set_self (bound atS)] at sy
      cases tx
      cases sy
      exact enlarge_at (Nat.le_succ _) parent
    · rw [List.getElem?_set_ne (Ne.symm selected)] at tx sy
      exact enlarge_at (Nat.le_succ _) (others selected tx sy)
  · have atChild : j = t.threads.length := by omega
    subst j
    rw [append_child] at tx
    have sourceChild := append_child s i parentS cs
    rw [← aligned] at sourceChild
    rw [sourceChild] at sy
    cases tx
    cases sy
    rw [append_length]
    change At slots _ _ (register r t.threads.length rChild t.threads.length) t.state s.state _ _
    simpa [register] using (enlarge_at (Nat.le_succ t.threads.length) child)

/-- A real birth preserves all old ranks, including the parent's. The
child witness uses the pre-birth pool length on both sides. -/
theorem register_child {r : Nat → Nat} {t s : Example18.Pool} {i rChild : Nat}
    {a b parentT parentS : Thread} {ct cs : Source.Expr}
    (held : Related slots r t s) (atT : t.threads[i]? = some a) (atS : s.threads[i]? = some b)
    (parent : At slots t.threads.length i (r i) t.state s.state parentT parentS)
    (child : At slots t.threads.length t.threads.length rChild t.state s.state (asThread ct) (asThread cs)) :
    Related slots (register r t.threads.length rChild)
      (replaceAndAppend t i parentT t.state [ct]) (replaceAndAppend s i parentS s.state [cs]) :=
  register_framed_child held.1 atT atS (fun _ tx sy => held.2 _ _ _ tx sy) parent child

theorem replay_and_append (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Example18.Pool} {i n childRank : Nat} {back : Sparse.State}
    {entry pt ps ct cs : Source.Expr} {spawned : List Source.Expr}
    (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inl (seq (.fork ct) pt)))
    (atS : s.threads[i]? = some (asThread entry))
    (actual : Step target t i spawned t')
    (replay : Trace source n (entry, s.state) (seq (.fork cs) ps, back))
    (effect : (slots i).effect t.state s.state t.state back)
    (parent : At slots t.threads.length i (r i) t.state back
      (.inl (seq (.val [.poison]) pt)) (.inl (seq (.val [.poison]) ps)))
    (child : At slots t.threads.length t.threads.length childRank t.state back (asThread ct) (asThread cs)) :
    let ready := s.replace i (.inl (seq (.fork cs) ps)) back
    spawned = [ct] ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step source) s (List.replicate n i) ready ∧
      ∃ s', Step source ready i [cs] s' ∧
        Related slots (register r t.threads.length childRank) t' s' ∧
        t'.threads[t.threads.length]? = some (asThread ct) ∧
        s'.threads[t.threads.length]? = some (asThread cs) ∧
        ∀ j, j < t.threads.length → register r t.threads.length childRank j = r j := by
  obtain ⟨rfl, rfl⟩ := fork_selected_inv atT actual
  intro ready
  have align : t.threads.length = ready.threads.length := by
    simpa [ready, Concurrent.Pool.replace] using held.1
  have atReady : ready.threads[i]? = some (.inl (seq (.fork cs) ps)) :=
    List.getElem?_set_self (bound atS)
  have paired := register_framed_child align atT atReady (fun apart tx sy => by
    change (s.threads.set i (.inl (seq (.fork cs) ps)))[_]? = _ at sy
    rw [List.getElem?_set_ne (Ne.symm apart)] at sy
    exact frame_at compat (bound atT) (Ne.symm apart) effect (held.2 _ _ _ tx sy)) parent child
  refine ⟨rfl, (local_replay replay).toPool atS, _, fork_selected atReady, paired, append_child .., ?_, ?_⟩
  · rw [align]
    exact append_child ..
  · intro j old
    simp [register, Nat.ne_of_lt old]

theorem ordinary_ready {r : Nat} {i : Nat} {a b : Thread} {t s : Sparse.State} {e : Source.Expr}
    (rel : SlotRelated (slots i) r a b t s) (found : a = .inl e) :
    Concurrent.Reducible (Entry.Scheduled.Step target) t e := by
  rcases rel with ⟨x, y, atX, _, related⟩ | ⟨_, _, atX, _⟩
  · obtain ⟨rfl, status⟩ := is_running (found.symm.trans atX)
    obtain ⟨out, step⟩ := (slots i).sim.ready related status
    exact ⟨asThread out.1, out.2, out.1, step, rfl⟩
  · rw [found] at atX
    cases atX

private theorem advance_ordinary (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Example18.Pool} {i : Nat} {e : Source.Expr} {b : Thread}
    (held : Related slots r t s) (atT : t.threads[i]? = some (.inl e)) (atS : s.threads[i]? = some b)
    (stored : SlotRelated (slots i) (r i) (.inl e) b t.state s.state)
    (actual : PoolStep (Entry.Scheduled.Step target) t i t') :
    ∃ n r' s', Finite.Steps source s (List.replicate n i) s' ∧ Related slots r' t' s' ∧
      (n = 0 → r' i < r i) ∧ ∀ j, j ≠ i → r' j = r j := by
  cases actual with
  | @run input next state found chosen =>
    cases Option.some.inj (found.symm.trans atT)
    rcases stored with ⟨a, back, atA, rfl, rel⟩ | ⟨_, _, impossible, _⟩
    · obtain ⟨rfl, _⟩ := is_running atA
      obtain ⟨out, edge, rfl⟩ := chosen
      obtain ⟨n, rank, after, trace, strict, nextRel, effect⟩ :=
        (slots i).advance (next := (out, state)) rel edge
      refine ⟨n, setRank r i rank, _, Finite.of_scheduled ((local_replay trace).toPool atS),
        replace held atT atS (.ordinary (.inl ⟨out, after.1, rfl, rfl, nextRel⟩))
          (fun apart other => frame_at compat (bound atT) apart effect other), ?_, ?_⟩
      · intro zero
        simpa [setRank] using strict zero
      · intro j other
        simp [setRank, other]
    · cases impossible

/-- A paired discard uses the ordinary scheduled binding rule on both sides. -/
theorem discard_selected {program : Program} {pool : Example18.Pool} {i : Nat}
    {result : Source.Result} {tail : Source.Expr}
    (lookup : pool.threads[i]? = some (.inl (seq result.toExpr tail))) :
    Step program pool i [] (pool.replace i (asThread tail) pool.state) :=
  empty_step_iff.mpr (.run lookup ⟨tail, allocation_step (bind_edge none result tail _), rfl⟩)

theorem discard_inv {program : Program} {pool out : Example18.Pool} {i : Nat}
    {result : Source.Result} {tail : Source.Expr} {spawned : List Source.Expr}
    (lookup : pool.threads[i]? = some (.inl (seq result.toExpr tail)))
    (actual : Step program pool i spawned out) :
    spawned = [] ∧ out = pool.replace i (asThread tail) pool.state := by
  have edge := allocation_step (bind_edge (program := program) none result tail pool.state)
  have empty := Finite.empty_of_ready lookup ⟨asThread tail, pool.state, tail, edge, rfl⟩ actual
  subst spawned
  cases empty_step_iff.mp actual with
  | @run input next state found chosen =>
    cases Option.some.inj (found.symm.trans lookup)
    obtain ⟨other, step, rfl⟩ := chosen
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Entry.Scheduled.primitive_unique (bind_edge none result tail _) step)
    exact ⟨rfl, rfl⟩

theorem selected (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Example18.Pool} {i : Nat} {spawned : List Source.Expr}
    (held : Related slots r t s) (actual : Step target t i spawned t') :
    ∃ n r' s', Finite.Steps source s (List.replicate n i) s' ∧ Related slots r' t' s' ∧
      (n = 0 → spawned = [] ∧ r' i < r i) ∧
      ∀ j, j < t.threads.length → (j ≠ i ∨ spawned ≠ []) → r' j = r j := by
  obtain ⟨e, atT⟩ := Finite.selected_lookup actual
  obtain ⟨b, atS⟩ := source_at held atT
  have stored := held.2 _ _ _ atT atS
  cases stored with
  | ordinary slot =>
    have empty := Finite.empty_of_ready atT (ordinary_ready slot rfl) actual
    subst spawned
    obtain ⟨n, r', s', run, next, strict, other⟩ :=
      advance_ordinary compat held atT atS slot (empty_step_iff.mp actual)
    exact ⟨n, r', s', run, next, fun zero => ⟨rfl, strict zero⟩,
      fun j _ h => other j (h.resolve_right (fun bad => bad rfl))⟩
  | discard v w tail =>
    obtain ⟨rfl, rfl⟩ := discard_inv atT actual
    refine ⟨1, r, _, .cons (discard_selected atS) .refl, ?_, nofun, fun _ _ _ => rfl⟩
    have sameRank : setRank r i (r i) = r := by
      funext j
      by_cases same : j = i <;> simp [setRank, same]
    rw [← sameRank]
    exact replace held atT atS tail (fun _ other => other)
  | pending rank parent children =>
    obtain ⟨rfl, rfl⟩ := fork_selected_inv atT actual
    have child := children t.threads.length (Nat.le_refl _)
    refine ⟨1, register r t.threads.length (rank t.threads.length), _, .cons (fork_selected atS) .refl,
      register_child held atT atS parent child, nofun, ?_⟩
    intro j old _
    simp [register, Nat.ne_of_lt old]
  | replayFork replay ranks parent children =>
    obtain ⟨n, pre, effect⟩ := replay.run .refl
    obtain ⟨_, first, last, birth, paired, _, _, kept⟩ :=
      replay_and_append compat held atT atS actual pre effect (parent .refl)
        (children .refl t.threads.length (Nat.le_refl _))
    have steps := Finite.append (Finite.of_scheduled first) (.cons birth .refl)
    rw [← List.replicate_succ'] at steps
    exact ⟨n + 1, _, last, steps, paired, nofun, fun j old _ => kept j old⟩

private theorem replace_self {t : Example18.Pool} {i : Nat} {a : Thread}
    (found : t.threads[i]? = some a) : t.replace i a t.state = t := by
  obtain ⟨index, same⟩ := List.getElem?_eq_some_iff.mp found
  rcases t with ⟨threads, state⟩
  simp only [Concurrent.Pool.replace, Concurrent.Pool.mk.injEq, and_true]
  exact same ▸ List.set_getElem_self index

theorem finish (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inr v)) :
    ∃ n r' s' w, Concurrent.PoolSteps (Entry.Scheduled.Step source) s (List.replicate n i) s' ∧
      Related slots r' t s' ∧ s'.threads[i]? = some (.inr w) ∧ observe v w ∧
      ∀ j, j ≠ i → r' j = r j := by
  obtain ⟨b, atS⟩ := source_at held atT
  have slot := held.2 i _ b atT atS
  cases slot with
  | ordinary slot =>
    rcases slot with ⟨a, b, atA, rfl, rel⟩ | ⟨_, w, eq, rfl, _, _, seen⟩
    · obtain ⟨n, w, back, trace, world, seen, effect⟩ := (slots i).finish rel (is_return atA)
      have result : asThread w.toExpr = .inr w := by cases w <;> rfl
      have replay := local_replay trace
      rw [result] at replay
      have actual := replay.toPool atS
      have paired := replace held atT atS
        (.ordinary (.inr ⟨v, w, rfl, rfl, rfl, world, seen⟩))
        (fun apart other => frame_at compat (bound atT) apart effect other)
      rw [replace_self atT] at paired
      exact ⟨n, _, _, w, actual, paired, List.getElem?_set_self (bound atS),
        seen, fun j other => by simp [setRank, other]⟩
    · cases eq
      exact ⟨0, r, s, w, .refl, held, atS, seen, fun _ _ => rfl⟩

theorem observe_returned (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    {i : Nat} {v w : Source.Result} (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inr v)) (atS : s.threads[i]? = some (.inr w)) :
    observe v w := by
  obtain ⟨n, _, _, v', replay, _, found, seen, _⟩ := finish compat held atT
  cases n with
  | zero =>
    cases replay
    have equal := Option.some.inj (atS.symm.trans found)
    cases equal
    exact seen
  | succ n =>
    cases replay with
    | cons first _ =>
      cases first with
      | run running _ =>
        rw [atS] at running
        cases running

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
