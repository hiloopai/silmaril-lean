module

public import Silmaril.SSA.MemoryDialects.Separation.Defs
import Silmaril.SSA.MemoryDialects.Simulation.Thms

/-! Locality and adequacy of the typed instructions. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects
open Silmaril.SSA.MemoryDialects Silmaril.Logic.Separation Silmaril.Logic.Separation.FirstOrder

variable {V R : Type}

private theorem mapped_join {h f H : Heap V} (j : Join h f H) {a : Nat} (ha : (h a).isSome) :
    f a = none ∧ h a = H a := by
  rcases j a with ⟨nil, _⟩ | both
  · simp [nil] at ha
  · exact both

private theorem update_join {h f H : Heap V} (j : Join h f H) {a : Nat} (hf : f a = none) (v : V) :
    Join (Function.update h a (some v)) f (Function.update H a (some v)) := by
  intro x
  by_cases eq : x = a
  · subst x
    exact .inr ⟨hf, by simp⟩
  · simpa [eq] using j x

private theorem update_singleton (a : Nat) (old v : V) :
    Function.update (FirstOrder.singleton a old) a (some v) = FirstOrder.singleton a v := by
  funext x
  by_cases e : x = a <;> simp [FirstOrder.singleton, e]

theorem queue_frame {b : Buffered V} {t a : Nat} {q : Buffer V} {F : Pred (Buffer V)}
    (pre : b.queues ∈ sep (pointsTo t q) F) (v : V) :
    (b.enqueue t a v).queues ∈ sep (pointsTo t (q ++ [(a, v)])) F := by
  obtain ⟨_, f, j, rfl, frame⟩ := pre
  obtain ⟨free, val⟩ := mapped_join j (a := t) (by simp [FirstOrder.singleton])
  simp [FirstOrder.singleton, Buffered.queues] at val
  have eq : (b.enqueue t a v).queues = Function.update b.queues t (some (q ++ [(a, v)])) := by
    funext u
    by_cases e : u = t <;> simp [Buffered.queues, Buffered.enqueue, e, val]
  rw [eq]
  exact ⟨_, f, update_join j free _, update_singleton .., frame⟩

theorem exclusive (a : Nat) (v w : V) (h : Heap V) : h ∉ sep (pointsTo a v) (pointsTo a w) := by
  rintro ⟨_, _, j, rfl, rfl⟩
  have bad := j a
  simp [SlotJoin, FirstOrder.singleton] at bad

variable [DecidableEq V] {P : Pred V} {cmd : Request V R} {Q : R → Pred V}

theorem frame (triple : Triple P cmd Q) (F : Pred V) :
    Triple (sep P F) cmd (fun r => sep (Q r) F) := by
  rintro H ⟨h, f, j, hp, hf⟩
  obtain ⟨safe, post⟩ := triple h hp
  constructor
  · cases cmd with
    | alloc => trivial
    | load | store | cas =>
      simp only [Request.safe] at safe ⊢
      rw [← (mapped_join j safe).2]
      exact safe
  · intro r v effect
    have both : f (cmd.address r) = none ∧ h (cmd.address r) = H (cmd.address r) := by
      cases cmd with
      | alloc =>
        have fresh : H r = none := by
          cases eq : H r <;> simp_all [Request.access, Request.address, Access.effect]
        rcases j r with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [Request.address]
      | load | store | cas => exact mapped_join j safe
    rw [← both.2] at effect
    exact ⟨_, f, update_join j both.1 _, post r v effect, hf⟩

theorem load (a : Nat) (v : V) :
    Triple (pointsTo a v) (.load a) (fun r => {h | r = v ∧ h ∈ pointsTo a v}) := by
  rintro _ rfl
  simp [Request.safe, Request.address, Request.access, Access.effect, FirstOrder.singleton,
    pointsTo, update_singleton]

theorem store (a : Nat) (x v : V) :
    Triple (pointsTo a x) (.store a v) (fun _ => pointsTo a v) := by
  rintro _ rfl
  simp [Request.safe, Request.address, Request.access, Access.effect, FirstOrder.singleton,
    pointsTo, update_singleton]

theorem alloc (v : V) : Triple emp (.alloc v) (fun a => pointsTo a v) := by
  rintro _ rfl
  refine ⟨trivial, ?_⟩
  intro a y he
  cases he
  funext x
  by_cases eq : x = a <;> simp [empty, FirstOrder.singleton, Request.address, eq]

theorem cas (a : Nat) (v x y : V) :
    Triple (pointsTo a v) (.cas a x y)
      (fun r => {h | r = decide (x = v) ∧ h ∈ pointsTo a (if r then y else v)}) := by
  rintro _ rfl
  refine ⟨by simp [Request.safe, FirstOrder.singleton], ?_⟩
  intro r w he
  cases r <;> by_cases eq : x = v <;>
    simp_all [Request.address, Request.access, Access.effect, FirstOrder.singleton, pointsTo, update_singleton]

private theorem enabled {h : Heap V} (safe : cmd.safe h) (room : cmd.room h) :
    ∃ r v, (cmd.access r).effect (h (cmd.address r)) = some v := by
  cases cmd with
  | alloc v =>
    obtain ⟨a, fresh⟩ := room
    exact ⟨a, v, by simp [Request.access, Request.address, fresh, Access.effect]⟩
  | load a =>
    obtain ⟨x, eq⟩ := Option.isSome_iff_exists.mp safe
    exact ⟨x, x, by simp [Request.access, Request.address, eq, Access.effect]⟩
  | store a v =>
    obtain ⟨x, eq⟩ := Option.isSome_iff_exists.mp safe
    exact ⟨(), v, by simp [Request.access, Request.address, eq, Access.effect]⟩
  | cas a x y =>
    obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp safe
    by_cases he : x = v
    · exact ⟨true, y, by simp [Request.access, Request.address, eq, Access.effect, he]⟩
    · exact ⟨false, v, by simp [Request.access, Request.address, eq, Access.effect, he]⟩

theorem sc_sound {s : World V} {t : Nat} (triple : Triple P cmd Q) (pre : s.heap ∈ P)
    (live : (s.control.thread t).live) (room : cmd.room s.heap)
    (typed : ∀ r, (cmd.access r).accepts (s.control.atomic (cmd.address r))) :
    (∃ r s', SCStep s (cmd.event t r) s') ∧
      ∀ r s', SCStep s (cmd.event t r) s' → s'.heap ∈ Q r := by
  obtain ⟨safe, post⟩ := triple _ pre
  obtain ⟨r, v, he⟩ := enabled safe room
  refine ⟨⟨r, _, .cell live (typed r) he⟩, ?_⟩
  intro reply s' step
  cases step with
  | cell _ _ effect => exact post _ _ effect

private theorem view_after {b : Buffered V} {t a : Nat} {k : Access V} {v : V}
    (empty : k.drains → b.queue t = []) (effect : k.effect (b.view t a) = some v) :
    (b.after t a k v).view t = Function.update (b.view t) a (some v) := by
  cases k with
  | write => exact Silmaril.SSA.MemoryDialects.view_enqueue ..
  | alloc | cas => simp [Buffered.after, Buffered.view, World.put, overlay, empty rfl]
  | read x =>
    have eq : b.view t a = some v := by
      cases he : b.view t a <;> simp_all [Access.effect]
    simp [Buffered.after, ← eq]

theorem tso_sound {b : Buffered V} {t : Nat} (triple : Triple P cmd Q) (pre : b.view t ∈ P)
    (live : (b.shared.control.thread t).live) (room : cmd.room (b.view t))
    (typed : ∀ r, (cmd.access r).accepts (b.shared.control.atomic (cmd.address r)))
    (drain : cmd.drains → b.queue t = []) :
    (∃ r b', TSOStep b (cmd.event t r) b') ∧
      ∀ r b', TSOStep b (cmd.event t r) b' → b'.view t ∈ Q r := by
  obtain ⟨safe, post⟩ := triple _ pre
  obtain ⟨r, v, he⟩ := enabled safe room
  have eq : (cmd.access r).drains = cmd.drains := by cases cmd <;> rfl
  refine ⟨⟨r, _, .cell live (typed r) (eq ▸ drain) he⟩, ?_⟩
  intro reply b' step
  cases step with
  | cell _ _ empty effect =>
    rw [view_after empty effect]
    exact post _ _ effect

end Silmaril.Proofs.SSA.MemoryDialects
