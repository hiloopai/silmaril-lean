module

public import Silmaril.SSA.ThreadCounterexamples.Defs
import Silmaril.Proofs.SSA.ThreadCounterexamples.Shared
import Silmaril.Proofs.SSA.ThreadCounterexamples.IDs
import Silmaril.Proofs.SSA.ThreadCounterexamples.Names

/-!
# Original scheduler observations

Krishnaswami's scheduler erases blocked runs from a nonfaulting output.
A private result still records which of its names are equal.
-/

namespace SSA.ThreadCounterexamples.Proofs

open Nom DeadlockOutcomes Ref SSA.Std ClosedPoolSafety

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {M : Machine 𝔸 (model 𝔸).sig (Heap 𝔸)}
  (hE : M.Equivariant) (hI : M.NoInvent) {a b : 𝔸}

private theorem legacy_exit {R : Type} (r : R) : legacy {.exit r} = some {some r} := by
  simp [legacy, Set.ext_iff, Option.forall, embed]

private theorem legacy_deadlock {R : Type} : legacy (R := R) {.deadlock} = some ∅ := by
  simp [legacy, Set.ext_iff, Option.forall, embed]

include hE hI in
public theorem shared_out (take : Bool) (w : Heap 𝔸) :
    M.withSched.out (run (closedPool (shared take))) w =
      if take then some ∅ else some {some (Res.mk ∅ (PUnit.unit, w))} := by
  rw [← legacy_pool hE, shared_pool hE hI]
  cases take
  · exact legacy_exit _
  · exact legacy_deadlock

include hE hI in
public theorem ids_out (proxy : Bool) (w : Heap 𝔸)
    (ha : a ∉ supp w) (hb : b ∉ supp w) (he : a = b ↔ proxy = false) :
    M.withSched.out (run (closedPool (ids proxy))) w = some {some (Res.mk {b, a} ((a, b), w))} := by
  rw [← legacy_pool hE, ids_pool hE hI proxy w ha hb he]
  exact legacy_exit _

include hE hI in
public theorem shared_ne (w : Heap 𝔸) :
    M.withSched.out (run (closedPool (shared true))) w ≠
      M.withSched.out (run (closedPool (shared false))) w := by
  rw [shared_out hE hI, shared_out hE hI]
  simp

include hE hI in
public theorem ids_observation (proxy : Bool) (w : Heap 𝔸) :
    ∃ r, M.withSched.out (run (closedPool (ids proxy))) w = some {some r} ∧
      (SameID r ↔ proxy = false) := by
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
  cases proxy
  · exact ⟨_, ids_out hE hI false w hb hb (by simp), (sameID_mk _ _ _ _).trans (by simp)⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert b (supp (𝔸 := 𝔸) w))
  rw [Finset.mem_insert, not_or] at ha
  have he : a = b ↔ true = false := by simp [ha.1]
  exact ⟨_, ids_out hE hI true w ha.2 hb he, (sameID_mk _ _ _ _).trans he⟩

include hE hI in
public theorem ids_ne (w : Heap 𝔸) :
    M.withSched.out (run (closedPool (ids true))) w ≠
      M.withSched.out (run (closedPool (ids false))) w := by
  obtain ⟨r, hr, er⟩ := ids_observation hE hI true w
  obtain ⟨s, hs, es⟩ := ids_observation hE hI false w
  rw [hr, hs]
  intro h
  have eq : r = s := Option.some.inj (Set.singleton_injective (Option.some.inj h))
  exact Bool.noConfusion (er.mp (eq.symm ▸ es.mpr rfl))

end SSA.ThreadCounterexamples.Proofs
