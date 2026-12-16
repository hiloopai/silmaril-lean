module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Defs
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Schedule

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs

open Silmaril.X86.MemoryModel.Tso RA.Simulation
open Sail.Futex (Addr Slots readWord)

variable {T : Type}

def Clean (words : Addr → Prop) (s : XState T) : Prop :=
  ∀ a, words a → ∀ x, RA.InSpan a.val 4 x → Clear s x

def Uniform (words : Addr → Prop) (r : RA.State T) : Prop :=
  ∀ a, words a → ∀ x, RA.InSpan a.val 4 x → r.latest x = r.latest a.val

def bytes (words : Addr → Prop) : Pairing T (XState T) (RA.State T) :=
  ⟨id, id, fun s r _ => Clean words s ∧ Uniform words r⟩

def parked (words : Addr → Prop) : Pairing T (XState T × Slots T) (RA.State T × Slots T) :=
  ⟨Prod.fst, Prod.fst, fun s r g => (bytes words).side s.1 r.1 g ∧ s.2 = r.2⟩

variable {words : Addr → Prop} {s v : XState T} {r u : RA.State T}

theorem initial_side (words : Addr → Prop) (m : Mem) :
    (bytes (T := T) words).side (xembed m) (RA.initial m) (fun _ => 0) :=
  ⟨(fun _ _ _ _ _ _ h => by cases h), fun _ _ _ _ => rfl⟩

theorem lift_parked {p : RA.State T → RA.State T → Prop}
    {rel : RA.State T × Slots T → RA.State T × Slots T → Prop} (slots : Slots T)
    (h : (bytes words).Transfer s v p)
    (lift : ∀ r u, p r u → rel (r, slots) (u, slots)) :
    (parked words).Transfer (s, slots) (v, slots) rel := by
  refine ⟨h.1, fun k => ?_⟩
  obtain ⟨l, hl⟩ := h.2 k
  refine ⟨l, fun c hc => ?_⟩
  obtain ⟨b, hb, start⟩ := hl c hc
  refine ⟨b, hb, ?_⟩
  rintro ⟨r, w⟩ g hm ⟨side, eq⟩
  change slots = w at eq
  subst w
  obtain ⟨u, f, next, aux, step⟩ := start r g hm side
  exact ⟨(u, slots), f, next, ⟨aux, rfl⟩, lift r u step⟩

theorem agree_word {k : Nat} {b : Buffers T} {g : RA.View} {a : Addr}
    (fit : Fits k b s) (hm : Match k s.memory b r g)
    (clear : ∀ x, RA.InSpan a.val 4 x → Clear s x) :
    readWord (RA.finalMem r) a = readWord s.memory a := by
  have eq (n : Nat) (hn : n < 4) :=
    (clear_byte fit hm (clear (a.val + n) (by unfold RA.InSpan; omega))).2
  have base : RA.finalMem r a.val = s.memory a.val := eq 0 (by decide)
  simp only [readWord, base, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide)]

variable [DecidableEq T]

private theorem clean_flush (hs : Clean words s) (h : XFlush s v) : Clean words v := by
  cases h with
  | head t a bs rest oldest =>
    intro key reserved x hx j w mem
    apply hs key reserved x hx j w
    by_cases eq : j = t
    · subst j
      rw [oldest]
      exact List.mem_cons_of_mem _ (by simpa using mem)
    · simpa [eq] using mem

private theorem clean_flushes (hs : Clean words s) (h : XFlushes s v) : Clean words v := by
  induction h with
  | refl => exact hs
  | tail _ step ih => exact clean_flush ih step

private theorem clean_step {e : XEvent T} (hs : Clean words s) (ok : StoreSafe words e)
    (h : XWeakStep s e v) : Clean words v := by
  obtain ⟨x, y, pre, instr, post⟩ := h
  have before := clean_flushes hs pre
  apply clean_flushes _ post
  cases instr with
  | store t a bs =>
    intro key reserved z hz j w mem
    by_cases eq : j = t
    · subst j
      simp only [enqueue, Function.update_self, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact before key reserved z hz t w old
      · exact ok key reserved z hz
    · exact before key reserved z hz j w (by simpa [enqueue, eq] using mem)
  | load | fence | rmw => exact before

private theorem uniform_step {e : XEvent T} (hs : Uniform words r) (ok : StoreSafe words e)
    (h : RA.Step r e u) : Uniform words u := by
  intro key reserved x hx
  cases h with
  | load | fence => exact hs key reserved x hx
  | store =>
    have base : RA.InSpan key.val 4 key.val := by unfold RA.InSpan; omega
    simp [RA.store, RA.advance, ok key reserved x hx, ok key reserved _ base, hs key reserved x hx]

theorem propagate (h : XFlush s v) : (bytes words).Transfer s v Eq := by
  apply (bytes words).lift (s := s) (v := v) (finite_flush h) (flush h)
  exact fun r _ _ _ side eq _ => ⟨r, eq, ⟨clean_flush side.1 h, side.2⟩, rfl⟩

theorem access {t : T} {c : V2.X86.x86Interface.Cmd} {reply : V2.X86.x86Interface.Reply c}
    {e : XEvent T} (h : Control.tso t c reply e s v) (ok : StoreSafe words e) :
    (bytes words).Transfer s v (RA.handler t c reply e) := by
  apply (bytes words).lift (s := s) (v := v) (finite_step (weak h)) (ordinaryMove h)
  exact fun _ _ u _ side st _ =>
    ⟨u, rfl, ⟨clean_step side.1 ok (weak h), uniform_step side.2 ok st⟩, h.1, st⟩

private theorem compare {k : Nat} {b : Buffers T} {g : RA.View} {e : Sail.Futex.Event T}
    {w w' : Slots T} (fit : Fits k b s) (hm : Match k s.memory b r g)
    (ok : Futex.ClearWait s e) (step : Sail.Futex.Step s.memory w e w') :
    Sail.Futex.Step (RA.finalMem r) w e w' := by
  cases e with
  | wait t a exp res => cases res <;> simpa [Sail.Futex.Step, agree_word fit hm ok] using step
  | wake => exact step
  | resume _ _ why => cases why <;> exact step

theorem futex {t : T} {c : Sail.Futex.Cmd} {reply : Sail.Futex.Reply c}
    {e : Sail.Futex.Event T} {a d : Slots T}
    {rel : RA.State T × Slots T → RA.State T × Slots T → Prop}
    (h : Sail.Futex.handler XState.memory t c reply e (s, a) (v, d))
    (ok : Futex.WaitSafe words e ∨ Futex.ClearWait s e)
    (lift : ∀ r, Sail.Futex.handler RA.finalMem t c reply e (r, a) (r, d) → rel (r, a) (r, d)) :
    (parked words).Transfer (s, a) (v, d) rel := by
  obtain ⟨obs, step, eq⟩ := h
  change v = s at eq
  subst v
  refine ⟨id, fun k => ⟨k, fun b fit => ⟨b, fit, ?_⟩⟩⟩
  rintro ⟨r, w⟩ g hm ⟨side, eq⟩
  change a = w at eq
  subst w
  have clear : Futex.ClearWait s e := by
    rcases ok with reserved | clear
    · cases e with
      | wait => exact side.1 _ reserved
      | wake | resume => trivial
    · exact clear
  exact ⟨(r, d), g, hm, ⟨side, rfl⟩, lift r ⟨obs, compare fit hm clear step, rfl⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs
