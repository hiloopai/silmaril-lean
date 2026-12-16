module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Owned.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Safety.Nodes

/-!
# Safety of permanent relay workers

In Neel Krishnaswami's pool calculus, the supported worker phases with their
prescribed resources form a post-fixed point of the one-step safety rules.
The proof permits every payload of the channel. It applies to arbitrary
postconditions since no worker phase stops or returns.
See NOTICES/KrishnaswamiSSA for source revision and attribution.
-/

namespace SSA.LocalDivergence.Relay.Proofs.Safety
open Nom SepAlg
open scoped ProdAlg

variable {X : Type} [Nominal ℤ X]
  {Q : Finset ℤ → Set (X × PartR)} {Sp : Finset ℤ → Set PartR} {D : Finset ℤ}
  {w : Worker} {i : ℕ} {q : Phase} {p : PartR}

private def workerRel (w : Worker) (i : ℕ) : SafeRelD ℤ sig World Formula X :=
  fun _ _ D c p => Supports (↑D : Set ℤ) c ∧ ∃ q, c = work w q ∧ Owned w i q p

private theorem nextWork (hs : Supports (↑D : Set ℤ) (work (X := X) w q)) (hp : Owned w i q p) :
    workerRel w i Q Sp D (work w q) p := ⟨hs, q, rfl, hp⟩

private theorem stepWork (hs : Supports (↑D : Set ℤ) (work (X := X) w q)) (hp : Owned w i q p) :
    engine.SafeDF sem (workerRel w i) Q Sp D (work w q) p := by
  cases q with
  | take t =>
    rw [work_take] at hs ⊢
    obtain ⟨_, hj, hn⟩ := hp.take_split
    exact stepAcquire (cl := fraction i false .channel) hs rfl hj fun r hr s p' h₁ h₂ hs' =>
      nextWork hs' (hn r hr s p' h₁ h₂)
  | look t =>
    rw [work_look] at hs ⊢
    obtain ⟨m, hm, _, hn⟩ := hp.look_read
    exact stepRead hs hm fun _ hs' => nextWork hs' hn
  | make a n t =>
    rw [work_make] at hs ⊢
    obtain ⟨hr, _, hj, hn⟩ := hp.make_split
    exact stepLock hs hr hj fun ℓ p' hj' hs' => nextWork hs' (hn ℓ p' hj')
  | collect a n t ℓ =>
    rw [work_collect] at hs ⊢
    obtain ⟨_, hj, hn⟩ := hp.collect_split
    exact stepAcquire (cl := LCell.full false (.sign w.id a n)) hs rfl hj
      fun r hr s p' h₁ h₂ hs' => nextWork hs' (hn r hr s p' h₁ h₂).2
  | write m t =>
    rw [work_write] at hs ⊢
    obtain ⟨hm, hn⟩ := hp.write_update
    exact stepWrite hs hm fun _ hs' => nextWork hs' hn
  | give m t =>
    rw [work_give] at hs ⊢
    obtain ⟨_, _, hj, hrj, hn⟩ := hp.give_split
    exact stepRelease hs hj ⟨m, rfl⟩ hrj fun p' hj' hs' => nextWork hs' (hn p' hj')
  | blocked =>
    rw [work_blocked] at hs ⊢
    exact stepBlocked hs

public theorem safe_work (hs : Supports (↑D : Set ℤ) (work (X := X) w q)) (hp : Owned w i q p) :
    engine.SafeD sem Q Sp D (work w q) p := by
  refine ⟨workerRel w i, nextWork hs hp, ?_⟩
  rintro _ _ _ _ _ ⟨hs', _, rfl, hp'⟩
  exact stepWork hs' hp'

end SSA.LocalDivergence.Relay.Proofs.Safety
