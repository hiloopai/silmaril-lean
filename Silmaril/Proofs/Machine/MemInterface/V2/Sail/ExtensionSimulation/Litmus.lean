module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Proofs

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.MemoryModel.Tso.Litmus (zeroMem)

private theorem next {S E : Type} {L : Cslib.LTS S (Control.Tick Unit E)}
    (silent : ∀ x y, ¬ L.Tr x (.silent ()) y) (env : ∀ x y, ¬ L.Tr x .env y)
    {x y : S} {e : E} {es : List E} (h : Visible.Runs L x (e :: es) y) :
    ∃ z, L.Tr x (.effect () e) z ∧ Visible.Runs L z es y := by
  obtain ⟨_, path, eq⟩ := h
  cases path with
  | refl => cases eq
  | @stepL _ tick z _ _ step tail =>
    cases tick with
    | env => exact (env _ _ step).elim
    | silent => exact (silent _ _ step).elim
    | effect =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact ⟨z, step, _, tail, rest⟩

open Sail.Futex in
theorem wait_tso :
    ∃ slots, Visible.Runs (run (tsoModel Unit) XState.memory wait)
      (0, tsoInitial zeroMem) waitWord (2, xembed (writeMem zeroMem 0 [1]), slots) := by
  let pending := enqueue (xembed zeroMem) () 0 [1]
  let slots := Function.update empty () (.pending key)
  let L := run (tsoModel Unit) XState.memory wait
  have wr : L.Tr (0, tsoInitial zeroMem) (.effect () (.inl (.store () 0 [1]))) (1, pending, empty) :=
    ⟨⟨.inl store, .ok (), .inl ⟨rfl, rfl, rfl⟩, rfl,
      ⟨.store _ _ rfl _ _, rfl, rfl, _, _, .refl, .store .., .refl⟩, rfl⟩, trivial⟩
  have park : L.Tr (1, pending, empty) (.effect () (.inr (.wait () key 0 .pending)))
      (2, pending, slots) :=
    ⟨⟨.inr (.wait key 0), .pending, .inr ⟨rfl, rfl, rfl⟩, .wait .., ⟨rfl, rfl, rfl⟩, rfl⟩, trivial⟩
  have commit : XFlush pending (xembed (writeMem zeroMem 0 [1])) := by
    have h := XFlush.head pending () 0 [1] [] rfl
    simpa [pending, enqueue, xembed] using h
  have flush : L.Tr (2, pending, slots) .env (2, xembed (writeMem zeroMem 0 [1]), slots) :=
    ⟨⟨rfl, commit, rfl⟩, trivial⟩
  exact ⟨slots, _, .stepL wr (.stepL park (.stepL flush .refl)), rfl⟩

open Sail.Futex in
theorem wait_not_ra (v : RA.State Unit × Slots Unit) :
    ¬ Visible.Runs (run (raModel Unit) RA.finalMem wait) (0, raInitial zeroMem) waitWord (2, v) := by
  intro h
  let L := run (raModel Unit) RA.finalMem wait
  have silent : ∀ x y, ¬ L.Tr x (.silent ()) y := fun _ _ h => h.1.1
  have env : ∀ x y, ¬ L.Tr x .env y := fun _ _ h => h.1.2.1
  obtain ⟨z, write, tail⟩ := next silent env h
  obtain ⟨_, cmp, _⟩ := next silent env tail
  obtain ⟨c, _, _, call⟩ := write.1
  rcases c with c | c
  · have st : RA.Step (RA.initial zeroMem) (.store () 0 [1]) z.2.1 := call.2.1.2
    have mem := (RA.store_latest st (fun _ _ => le_rfl)).1
    obtain ⟨_, _, _, _, test, _⟩ := run_extra.mp cmp
    have wrong : readWord (RA.finalMem z.2.1) key = some 0 := test.2.1
    rw [mem, RA.finalMem_initial] at wrong
    cases wrong
  · exact call.elim

open Sail.AtomicWord in
theorem update_sc :
    Visible.Runs (update.run (scModel Unit).handle Control.noEnv) (0, zeroMem)
      updateWord (2, put (writeMem zeroMem 0 [1]) key 0) := by
  let L := update.run (scModel Unit).handle Control.noEnv
  have wr : L.Tr (0, zeroMem) (.effect () (.inl (.store () 0 [1]))) (1, writeMem zeroMem 0 [1]) :=
    ⟨.inl store, .ok (), .inl ⟨rfl, rfl, rfl⟩, .store _ _ rfl _ _, rfl, rfl, rfl⟩
  have next : L.Tr (1, writeMem zeroMem 0 [1]) (.effect () (.inr ⟨(), unlock key, 1⟩))
      (2, put (writeMem zeroMem 0 [1]) key 0) :=
    ⟨.inr (unlock key), (1 : BitVec 32), .inr ⟨rfl, rfl, rfl⟩, sc_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  exact ⟨_, .stepL wr (.stepL next .refl), rfl⟩

open Sail.AtomicWord in
theorem update_not_ra (v : RA.State Unit) :
    ¬ Visible.Runs (update.run (raModel Unit).handle RA.noEnv)
      (0, RA.initial zeroMem) updateWord (2, v) := by
  intro h
  let L := update.run (raModel Unit).handle RA.noEnv
  have silent : ∀ x y, ¬ L.Tr x (.silent ()) y := fun _ _ h => h.1
  have env : ∀ x y, ¬ L.Tr x .env y := fun _ _ h => h.2
  obtain ⟨⟨_, r⟩, ⟨c, _, _, write⟩, tail⟩ := next silent env h
  obtain ⟨_, ⟨d, old, _, atom⟩, _⟩ := next silent env tail
  rcases c with c | c
  · rcases d with d | d
    · exact atom.elim
    · have eq : d = unlock key := (congrArg Event.cmd atom.1).symm
      have coh : coherent r () key := by simpa [eq, unlock] using atom.2.2.1
      have uniform := (coh 1 (by decide)).1
      have st : RA.Step (RA.initial zeroMem) (.store () 0 [1]) r := write.2
      cases st with
      | store _ _ _ k pos _ _ =>
        simp [RA.store, RA.initial, RA.advance, RA.InSpan, key] at uniform
        omega
  · exact write.elim

open Sail.AtomicWord.WithFutex in
theorem handoff {m : Mem} {a : Sail.Futex.Addr} (free : Sail.Futex.readWord m a = some 0) :
    ∃ v w, Handoff (Sail.AtomicWord.tsoModel Bool) XState.memory a (xembed m) v ∧
      Visible.Runs (run (Sail.AtomicWord.raModel Bool) RA.finalMem (fragment a).interleave)
        (pcs .start .start, RA.initial m, Sail.Futex.empty) (Visible.events (schedule a))
        (pcs .done .held, w, Sail.Futex.empty) ∧
      RA.finalMem w = v.memory ∧ Sail.Futex.readWord v.memory a = some 2 := by
  obtain ⟨v, trace, empty, bits⟩ := tso_handoff free
  have ok : ∀ e ∈ Visible.events (schedule a), WithFutex.Allowed (· = a) e := by
    simp [schedule, Visible.events, WithFutex.Allowed, Futex.WaitSafe,
      Sail.AtomicWord.fast, Sail.AtomicWord.contend, Sail.AtomicWord.unlock]
  obtain ⟨⟨w, slots⟩, h, eq, endpt⟩ := WithFutex.tso_ra
    (P := (fragment a).interleave) (q := pcs .start .start) (q' := pcs .done .held)
    (m := m) (v := (v, Sail.Futex.empty)) ⟨_, trace, rfl⟩ ok
  change Sail.Futex.empty = slots at eq
  subst slots
  have drained : v = xembed v.memory := by
    cases v
    exact congrArg (XState.mk _) (funext empty)
  exact ⟨v, w, trace, h, endpt _ drained, bits⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Proofs
