module

public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs

open Silmaril.X86.MemoryModel.Tso Silmaril.SSA
open MemoryDialects (sc tso ra)

variable {s s' : World} {b b' : FIFO} {es : List Cell} {u : Mem}

theorem read_one (m : Mem) (a : Nat) (v : Byte) :
    readMem m a 1 = some [v] ↔ m a = some v := by
  cases h : m a <;> simp [readMem, h]

theorem entry_one (a : Nat) (v : Byte) (x : Nat) :
    entryByte a [v] x = if x = a then some v else none := by
  split
  · subst x; simp [entryByte]
  · rw [RA.entry_none]; simp [RA.InSpan]; omega

private theorem write_one (m : Mem) (a : Nat) (v : Byte) :
    writeMem m a [v] = Function.update m a (some v) := by
  funext x
  by_cases h : x = a <;> simp [writeMem, entry_one, h]

private theorem ready_put {e : Cell} (h : ready s e) (a : Nat) (v : Byte) :
    ready (s.put a v) e := by
  cases e <;> simp only [ready, MemoryDialects.World.put] at *
  case fence => exact h
  all_goals refine ⟨h.1, h.2.1, ?_⟩; rw [Function.update_apply]; split <;> simp_all

private theorem read_effect (x : Option Byte) (v w : Byte) :
    (MemoryDialects.Access.read v).effect x = some w ↔ x = some v ∧ w = v := by
  cases x <;> simp [MemoryDialects.Access.effect]; grind

private theorem write_effect (x : Option Byte) (v w : Byte) :
    (MemoryDialects.Access.write v).effect x = some w ↔ x.isSome ∧ w = v := by
  cases x <;> simp [MemoryDialects.Access.effect, eq_comm]

private theorem unchanged {a : Nat} {v : Byte} (h : s.heap a = some v) :
    s.put a v = s := by simp [MemoryDialects.World.put, ← h]

private theorem fence_ctrl {c d : MemoryDialects.Control} {t : Nat} :
    c.step t .fence = .ok d ↔ (c.thread t).live ∧ d = c := by
  simp [MemoryDialects.Control.step]; grind

theorem sc_path (h : Execution SCStep s.heap (es.map sail) u)
    (hr : ∀ e ∈ es, ready s e) : (sc Byte).Path s (es.map ssa) { s with heap := u } := by
  induction es generalizing s with
  | nil => cases h; exact .nil _
  | cons e es ih =>
    have ok := hr e (.head _)
    have more := fun f hf => hr f (.tail e hf)
    cases h with
    | cons step run =>
      cases e <;> cases step
      case load.load t a v data =>
        have val := (read_one _ _ _).mp data
        have st : MemoryDialects.SCStep s (ssa (.load t a v)) (s.put a v) :=
          .cell ok.1 (by simp [MemoryDialects.Access.accepts, ok.2.1])
            ((read_effect _ _ _).mpr ⟨val, rfl⟩)
        rw [unchanged val] at st
        exact .visible st (ih run more)
      case store.store t a v =>
        rw [write_one] at run
        exact .visible (MemoryDialects.SCStep.cell ok.1 (by simp [MemoryDialects.Access.accepts, ok.2.1])
          ((write_effect _ _ _).mpr ⟨ok.2.2, rfl⟩))
          (ih (s := s.put a v) run (fun f hf => ready_put (more f hf) _ _))
      case fence.fence =>
        exact .visible (MemoryDialects.SCStep.sync (fence_ctrl.mpr ⟨ok.1, rfl⟩)) (ih run more)

theorem sc_recover (path : (sc Byte).Path s (es.map ssa) s') :
    Execution SCStep s.heap (es.map sail) s'.heap := by
  induction es generalizing s with
  | nil => cases path with
    | nil => exact .nil _
    | silent h _ => exact False.elim h
  | cons e es ih =>
    cases path with
    | silent h _ => exact False.elim h
    | visible step path =>
      have tail := ih path
      cases e <;> cases step
      case load.cell t a v _ _ eff =>
        obtain ⟨val, rfl⟩ := (read_effect _ _ _).mp eff
        rw [unchanged val] at tail
        exact .cons (.load _ _ _ _ ((read_one _ _ _).mpr val)) tail
      case store.cell t a v _ _ eff =>
        obtain ⟨_, rfl⟩ := (write_effect _ _ _).mp eff
        exact .cons (.store _ _ _ _) (by simpa [write_one, MemoryDialects.World.put] using tail)
      case fence.sync => exact .cons (.fence _ _) tail

private theorem overlay_eq (q : MemoryDialects.Buffer Byte) (m : Mem) (x : Nat) :
    (readBufByte x (q.map entry)).or (m x) = MemoryDialects.overlay m q x := by
  induction q generalizing m with
  | nil => rfl
  | cons w q ih =>
    rcases w with ⟨a, v⟩
    change ((readBufByte x (q.map entry)).or (entryByte a [v] x)).or (m x) =
      MemoryDialects.overlay (Function.update m a (some v)) q x
    rw [Option.or_assoc, ← ih, ← write_one]; rfl

theorem view_eq (b : FIFO) (t : Nat) : viewMem (bytes b) t = b.view t :=
  funext (overlay_eq _ _)

private theorem view_some {t a : Nat} (h : (b.shared.heap a).isSome) :
    (b.view t a).isSome := by
  rw [← view_eq]
  unfold viewMem
  cases readBufByte a ((bytes b).buffer t) <;> simp [bytes, h]

private theorem map_queue (f : Nat → MemoryDialects.Buffer Byte) (t : Nat) (q : MemoryDialects.Buffer Byte) :
    (fun u => (Function.update f t q u).map entry) =
      Function.update (fun u => (f u).map entry) t (q.map entry) := by
  funext u
  by_cases h : u = t <;> simp [h]

private theorem enqueue_eq (t a : Nat) (v : Byte) :
    bytes (b.enqueue t a v) = enqueue (bytes b) t a [v] := by
  simp [bytes, MemoryDialects.Buffered.enqueue, enqueue, map_queue, entry]

private theorem flush_eq (t a : Nat) (v : Byte) (rest : MemoryDialects.Buffer Byte) :
    bytes ⟨b.shared.put a v, Function.update b.queue t rest⟩ =
      ⟨writeMem (bytes b).memory a [v], Function.update (bytes b).buffer t (rest.map entry)⟩ := by
  simp [bytes, MemoryDialects.World.put, write_one, map_queue]

private theorem unflush {x : XState Nat} (h : XFlush (bytes b) x) :
    ∃ c, MemoryDialects.Flush b c ∧ bytes c = x ∧ c.shared.control = b.shared.control ∧
      ∀ e, ready b.shared e → ready c.shared e := by
  cases h with
  | head t a bs rest oldest =>
    cases eq : b.queue t with
    | nil => simp [bytes, eq] at oldest
    | cons w q =>
      rcases w with ⟨a', v⟩
      simp [bytes, eq, entry] at oldest
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := oldest
      exact ⟨_, .head eq, flush_eq _ _ _ _, rfl, fun _ h => ready_put h _ _⟩

private theorem unflushes {x y : XState Nat} (h : XFlushes x y) (eq : bytes b = x) :
    ∃ c, Relation.ReflTransGen MemoryDialects.Flush b c ∧ bytes c = y ∧
      c.shared.control = b.shared.control ∧ ∀ e, ready b.shared e → ready c.shared e := by
  induction h with
  | refl => exact ⟨b, .refl, eq, rfl, fun _ h => h⟩
  | tail _ st ih =>
    obtain ⟨c, h, rfl, ctrl, ok⟩ := ih
    obtain ⟨d, hd, eq', ctrl', ok'⟩ := unflush st
    exact ⟨d, h.tail hd, eq', ctrl'.trans ctrl, fun e he => ok' e (ok e he)⟩

private theorem unstep {x : XState Nat} {e : Cell}
    (h : XStep (bytes b) (sail e) x) (ok : ready b.shared e) :
    ∃ c, MemoryDialects.TSOStep b (ssa e) c ∧ bytes c = x ∧ c.shared = b.shared := by
  cases e <;> cases h
  case load.load t a v data =>
    rw [readView, view_eq] at data
    exact ⟨_, .cell ok.1 (by simp [MemoryDialects.Access.accepts, ok.2.1])
      (by simp [MemoryDialects.Access.drains]) ((read_effect _ _ _).mpr ⟨(read_one _ _ _).mp data, rfl⟩),
      rfl, rfl⟩
  case store.store t a v =>
    exact ⟨_, .cell ok.1 (by simp [MemoryDialects.Access.accepts, ok.2.1])
      (by simp [MemoryDialects.Access.drains]) ((write_effect _ _ _).mpr ⟨view_some ok.2.2, rfl⟩),
      enqueue_eq _ _ _, rfl⟩
  case fence.fence t empty =>
    exact ⟨_, .sync (by simpa [bytes] using empty) (fence_ctrl.mpr ⟨ok.1, rfl⟩), rfl, rfl⟩

private theorem silent {c : FIFO} {log : List (MemoryDialects.Event Byte)}
    (h : Relation.ReflTransGen MemoryDialects.Flush b c) (p : (tso Byte).Path c log b') :
    (tso Byte).Path b log b' := by
  induction h with
  | refl => exact p
  | tail _ f ih => exact ih (.silent f p)

theorem tso_path {x : XState Nat} (h : Execution XWeakStep (bytes b) (es.map sail) x)
    (hr : ∀ e ∈ es, ready b.shared e) :
    ∃ c, (tso Byte).Path b (es.map ssa) c ∧ bytes c = x ∧ c.shared.control = b.shared.control := by
  induction es generalizing b with
  | nil => cases h; exact ⟨_, .nil _, rfl, rfl⟩
  | cons e es ih =>
    cases h with
    | cons step run =>
      obtain ⟨_, _, pre, st, post⟩ := step
      obtain ⟨d, hd, rfl, cd, od⟩ := unflushes pre rfl
      obtain ⟨f, hf, rfl, sf⟩ := unstep st (od e (hr e (.head _)))
      obtain ⟨g, hg, rfl, cg, og⟩ := unflushes post rfl
      obtain ⟨c, hc, ec, cc⟩ := ih run (fun i hi => og i (sf ▸ od i (hr i (.tail e hi))))
      exact ⟨c, silent hd (.visible hf (silent hg hc)), ec, by rw [cc, cg, sf, cd]⟩

theorem tso_result (h : Execution XWeakStep (xembed s.heap) (es.map sail) (xembed u))
    (hr : ∀ e ∈ es, ready s e) : (MemoryDialects.tsoObs s).result (es.map ssa) { s with heap := u } := by
  obtain ⟨b, path, he, hc⟩ := tso_path (b := s.embed) h hr
  have hm : b.shared.heap = u := congrArg XState.memory he
  have hb (t) := congrArg (fun x => x.buffer t) he
  refine ⟨b, path, fun t => by simpa [bytes, xembed] using hb t, ?_⟩
  change b.shared.control = s.control at hc
  rw [← hm, ← hc]

private theorem flush {b c : FIFO} (h : MemoryDialects.Flush b c) : XFlush (bytes b) (bytes c) := by
  cases h with
  | head eq =>
    rw [flush_eq]
    exact .head _ _ _ _ _ (by simp [bytes, eq, entry])

private theorem issue {e : Cell} (st : MemoryDialects.TSOStep b (ssa e) b') :
    XStep (bytes b) (sail e) (bytes b') := by
  cases e <;> cases st
  case load.cell t a v _ _ _ eff =>
    have val := ((read_effect _ _ _).mp eff).1
    exact .load _ _ _ _ (by rw [readView, view_eq]; exact (read_one _ _ _).mpr val)
  case store.cell t a v _ _ _ eff =>
    obtain ⟨_, rfl⟩ := (write_effect _ _ _).mp eff
    simp only [MemoryDialects.Buffered.after, enqueue_eq]
    exact .store _ _ _ _
  case fence.sync empty _ => exact .fence _ _ (by simp [bytes, empty])

private theorem recover {labels : List (MemoryDialects.Event Byte)} {z : XState Nat}
    (path : (tso Byte).Path b labels b') (he : labels = es.map ssa)
    (before : XFlushes z (bytes b)) :
    XFlushes z (bytes b') ∧ es = [] ∨ Execution XWeakStep z (es.map sail) (bytes b') := by
  induction path generalizing es z with
  | nil => exact .inl ⟨before, by simpa using he.symm⟩
  | silent h _ ih => exact ih he (before.tail (flush h))
  | visible st _ ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨rfl, rest⟩ := List.cons.inj he
      rcases ih rest .refl with ⟨after, rfl⟩ | run
      · exact .inr (.cons ⟨_, _, before, issue st, after⟩ (.nil _))
      · exact .inr (.cons ⟨_, _, before, issue st, .refl⟩ run)

theorem tso_recover (path : (tso Byte).Path s.embed (es.map ssa) b) :
    Execution XWeakStep (xembed s.heap) (es.map sail) (bytes b) := by
  rcases recover path rfl .refl with ⟨fs, rfl⟩ | run
  · rcases fs.cases_head with eq | ⟨_, st, _⟩
    · rw [← eq]; exact .nil _
    · cases st with | head _ _ _ _ h => cases h
  · exact run

theorem drained (h : b.drained) : bytes b = xembed b.shared.heap := by
  unfold bytes xembed
  congr 1
  funext t; rw [h t]; rfl

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs
