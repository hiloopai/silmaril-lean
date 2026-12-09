module

public import Silmaril.Machine.BPF.CallSafety.Defs
import Silmaril.Machine.BPF.Extended.Thms
import Silmaril.Machine.BPF.Safety.Thms
import Silmaril.Proofs.Machine.BPF.CallSafety.State
import Silmaril.Proofs.Machine.BPF.CallSafety.Core
import Silmaril.Proofs.Machine.BPF.CallSafety.Calls
import Silmaril.Proofs.Machine.BPF.CallSafety.Retention

public section
namespace Silmaril.Proofs.Machine.BPF.CallSafety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.CallSafety
open Extended
variable {H K σ : Type} {policy : Policy H K} {cfg : Config} {p : Program H K}
    {env : Environment H K σ}

theorem models (hc : Contract policy env) :
    Verifier.Models (system policy cfg p env) Covers (entry policy) (transfer policy p) := by
  refine ⟨fun _ hs => start policy cfg p env hs, ?_⟩
  intro a s bs h ok
  unfold transfer at ok
  rw [h.base.pc] at ok
  cases e : fetch p s.pc with
  | none => simp [e] at ok
  | some insn =>
    cases insn with
    | helper id | kfunc id =>
      simp only [e] at ok
      exact call hc h (by simp [dispatch, e]) ok
    | core i =>
      simp only [e] at ok
      have noCall : ∀ req, dispatch cfg p s = .call req → Permitted policy req := by
        simp [dispatch, e]
      cases extra : specialize a i with
      | some next =>
        simp only [extra, Option.some.injEq] at ok
        subst bs
        obtain ⟨u, edge, covered⟩ := specialized cfg h extra
        refine ⟨⟨noCall, ?_⟩, ?_⟩
        · intro _ _ bad
          cases ((step_core e _).mp bad).trans edge
        · intro _ step
          cases ((step_core e _).mp step).trans edge
          exact covered
      | none =>
        simp only [extra, Option.map_eq_some_iff] at ok
        obtain ⟨next, analyzed, rfl⟩ := ok
        have base : Safety.transfer p a.base = some next := by
          simp only [Safety.transfer, h.base.pc, e, analyzed]
        obtain ⟨good, follow⟩ := (Safety.models cfg p env).localStep _ _ _ h.base base
        refine ⟨⟨noCall, fun e t bad => (good e t bad).elim⟩, ?_⟩
        intro t step
        obtain ⟨b, hb, covered⟩ := follow t step
        exact ⟨a.inheritTags i b, List.mem_map.mpr ⟨b, hb, rfl⟩,
          inheritTags h covered ((step_core e _).mp step).symm⟩

theorem failure (safe : Verifier.Safe (system policy cfg p env))
    {n : Nat} {s : State σ} {r : RunResult σ}
    (path : Run cfg p env n s r) (reach : Verifier.Reach (system policy cfg p env) s) :
    ∀ e t, r = .stop (.fault e) t → ExternalFailure policy cfg p env e t := by
  induction path with
  | exhausted => simp
  | stop edge =>
    intro e t eq
    cases eq
    exact (safe _ reach).2 e _ edge
  | next edge _ ih => exact ih (.next reach edge)

end Silmaril.Proofs.Machine.BPF.CallSafety
