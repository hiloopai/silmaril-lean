module

public import Silmaril.Machine.BPF.Isolation.Defs
public import Silmaril.Machine.BPF.Semantics.Thms
public import Silmaril.Machine.BPF.Safety.Thms
import Silmaril.Proofs.Machine.BPF.Isolation.Steps
import Silmaril.Proofs.Machine.BPF.Isolation.Invariant
import Silmaril.Proofs.Machine.BPF.Isolation.Singleton

public section

namespace Silmaril.Machine.BPF.Isolation
open Extended

variable {H K T σ : Type} {cfg : Config} {support : Verifier.Pred (Program H K)}
variable {env other : Environment H K σ} {p : Program H K} {ps : T → Program H K}

/-! ## Memory separation -/

theorem view_private (s : State σ) (w : World σ) {i} (hi : stack i) :
    (view s w).world.memory i = s.world.memory i := by
  simp [view, Semantics.refresh, overlay, hi]

theorem view_shared (s : State σ) (w : World σ) {i} (hi : ¬ stack i) :
    (view s w).world.memory i = w.memory i := by
  simp [view, Semantics.refresh, overlay, hi]

theorem step_parts {x e y} (h : (system support cfg env ps).step x e y) :
    ∃ s, x.1 e.1 = .next s ∧ Step cfg (ps e.1) env (view s x.2) (y.1 e.1) ∧
      y.2 = overlay x.2 (y.1 e.1).state.world :=
  Proofs.Machine.BPF.Isolation.step_parts h

theorem other_stack {x e y} (h : (system support cfg env ps).step x e y)
    {j} (hj : j ≠ e.1) {i} (hi : stack i) :
    (view (y.1 j).state y.2).world.memory i = (view (x.1 j).state x.2).world.memory i := by
  rw [view_private _ _ hi, view_private _ _ hi, h.2 j hj]

theorem shared_stack {x es y} (h : Model.Path (system support cfg env ps) x es y)
    {i} (hi : stack i) : y.2.memory i = x.2.memory i :=
  Proofs.Machine.BPF.Isolation.shared_stack h hi

/-- Exact finite and infinite one-thread runs, after masking the shared return's stack. -/
theorem singleton_iff (w : World σ) (ctx : Word)
    (run : Model.Run (Semantics.Tick H K σ) (Word × World σ) Reject) :
    (profile support cfg env).allows (fun _ : Unit => p) (w, fun _ => ctx)
      (run.map Model.tag Model.singleton Model.tag) ↔
      ∃ r, (Semantics.extendedProfile support cfg env (fun v => initial w v)).allows p ctx r ∧
        r.map id (sharedReturn w) id = run :=
  Proofs.Machine.BPF.Isolation.singleton_iff w ctx run

/-! ## Supported domains and safety -/

/-- Support means semantic fault freedom from standard VM entry for every environment. -/
theorem check_supported (fuel : Nat) :
    Verifier.Included (Verifier.accepts (Safety.check fuel)) (sequential cfg env).supported :=
  Safety.check_sound fuel

theorem sequential_sound (fuel : Nat) :
    Verifier.Sound (Safety.check fuel) (Semantics.safePrograms (sequential cfg env)) := by
  intro p ok
  have hs := Safety.check_sound fuel p ok
  exact Semantics.extended_safe_of_runs hs (fun i n f => hs σ cfg env i.1 i.2 n (.ub f))

theorem accepted_supported {fuel} (h : accepted fuel ps) :
    (profile Safety.FaultFree cfg env).supported ps :=
  fun j => Safety.check_sound fuel (ps j) (h j)

/-- No assumptions on the other programs, the replies, or the scheduling of this thread. -/
theorem checked_thread {fuel w ctx es y} (j : T) (ok : Safety.check fuel (ps j) = true)
    (path : Model.Path (system support cfg env ps) (start w ctx) es y) (reason t) :
    y.1 j ≠ .stop (.fault reason) t :=
  Proofs.Machine.BPF.Isolation.checked_thread j ok path reason t

theorem checked_core {fuel w ctx es y} (j : T) (ok : Safety.check fuel (ps j) = true)
    (path : Model.Path (system support cfg env ps) (start w ctx) es y) {s}
    (active : y.1 j = .next s) : ∃ i, fetch (ps j) s.pc = some (.core i) :=
  Proofs.Machine.BPF.Isolation.checked_core j ok path active

/-- A finite global outcome excludes both UB and rejection for every interleaving. -/
theorem checked_returns {fuel i es r} (ok : accepted fuel ps)
    (h : (profile support cfg env).allows ps i (.finite es r)) : ∃ v, r = .returned v :=
  Proofs.Machine.BPF.Isolation.checked_returns ok h

theorem concurrent_sound (fuel : Nat) :
    Model.Profile.Sound (accepted (T := T) fuel) (profile Safety.FaultFree cfg env) := by
  intro ps ok; refine (Semantics.safe_iff _ ps).2 ⟨accepted_supported ok, ?_⟩
  rintro i ⟨es, hr⟩
  obtain ⟨_, bad⟩ := checked_returns ok hr; cases bad

/-- Accepted programs never consult the oracle, even on infinite executions. -/
theorem checked_env_iff {fuel i r} (ok : accepted fuel ps) :
    (profile support cfg env).allows ps i r ↔ (profile support cfg other).allows ps i r :=
  ⟨Proofs.Machine.BPF.Isolation.change_env ok, Proofs.Machine.BPF.Isolation.change_env ok⟩

theorem checked_nonempty {fuel} (ok : accepted fuel ps) (hs : ∀ j, support (ps j)) :
    (profile support cfg env).NonemptyOn ps :=
  Proofs.Machine.BPF.Isolation.checked_nonempty ok hs

theorem sequential_nonempty {fuel} (ok : Safety.check fuel p = true) :
    (sequential cfg env).NonemptyOn p :=
  Proofs.Machine.BPF.Isolation.sequential_nonempty_of_singleton
    (checked_nonempty (fun _ => ok) (fun _ => Safety.check_sound fuel p ok))

/-! ## Runnable schedules -/

variable [DecidableEq T] {d : Oracle H K σ}

theorem turn_step (ok : ∀ q, env q (d q)) {j x e y}
    (h : turn cfg ps d j x = some (e, y)) :
    (system support cfg env ps).step x (j, e) y :=
  Proofs.Machine.BPF.Isolation.turn_step ok h

theorem schedule_path (ok : ∀ q, env q (d q)) {js x es y}
    (h : schedule cfg ps d js x = some (es, y)) :
    Model.Path (system support cfg env ps) x es y :=
  Proofs.Machine.BPF.Isolation.schedule_path ok h

theorem schedule_allows (ok : ∀ q, env q (d q)) {w ctx js es y r}
    (hs : ∀ j, support (ps j)) (h : schedule cfg ps d js (start w ctx) = some (es, y))
    (hf : (system support cfg env ps).final y r) :
    (profile support cfg env).allows ps (w, ctx) (.finite es r) :=
  ⟨hs, _, rfl, _, schedule_path ok h, hf⟩

end Silmaril.Machine.BPF.Isolation
